import Weave
import Conjectures.Goldbach.BmorPsiPerQSmall.Position

namespace G018Weave
open G018Wheel Finset
noncomputable section
variable {c : Cfg} {u t x a b i j k m h n r z : Nat}

/- Projection onto one color. The mask starts at the left edge of that color. -/
def row (u a h m r : Nat) :=
  (range Width).filter fun i =>
    a+i < Width ∧ (30*(u+a+i)+r).Prime ∧ (i/h)%m = 0

theorem cutbit (hz : PageSpec u r z) (hh : 0 < h) (hm : 0 < m) (a i : Nat) :
    ((z >>> a) &&& bars h m).testBit i = true ↔ i ∈ row u a h m r := by
  rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_shiftRight, hz, row, mem_filter, mem_range]
  by_cases hi : i < Width
  · have hlt : h*(i/h) < 280000 :=
      lt_of_le_of_lt (Nat.mul_div_le i h) (by unfold Width at hi;omega)
    have h1 := bar_bit hh hm hlt (Nat.mod_lt i hh)
    rw [Nat.div_add_mod] at h1
    rw [h1,decide_eq_true_eq]
    simp only [add_assoc, hi, true_and, and_assoc]
  · have hle : ¬ a+i < Width := by omega
    simp [hi,hle]

theorem cutword (hz : PageSpec u r z) (hh : 0 < h) (hm : 0 < m) (a s : Nat) :
    ((z >>> a) &&& bars h m) <<< s = atoms 1 (row u a h m r) (fun i => i+s) := by
  have he : (z >>> a) &&& bars h m =
      tiles 1 Width (fun i => if i ∈ row u a h m r then 1 else 0) := by
    apply Nat.eq_of_testBit_eq
    intro i
    have hs : ∀ i < Width, (if i ∈ row u a h m r then 1 else 0) < 2^1 := by
      intro j _
      split <;> decide
    rw [tile_cases (by decide) hs]
    apply Bool.eq_iff_iff.mpr
    rw [cutbit hz hh hm, Bool.and_eq_true,decide_eq_true_eq,Nat.div_one,Nat.mod_one,Nat.testBit_zero]
    by_cases hi : i ∈ row u a h m r
    · simp [hi,mem_range.mp (mem_filter.mp hi).1]
    · simp [hi]
  rw [Nat.shiftLeft_eq,he,tiles,sum_mul, atoms]
  conv_rhs => unfold row; rw [sum_filter]
  refine sum_congr rfl fun i hi => ?_
  by_cases hpr : i ∈ row u a h m r
  · simp [hpr, (mem_filter.mp hpr).2, pow_add]
  · have hn := fun h => hpr (mem_filter.mpr ⟨hi,h⟩)
    rw [ite_eq_right hpr, ite_eq_right hn]
    simp

def bandCut (c : Cfg) (u a h m r : Nat) :=
  if r % c.g = c.b then
    atoms c.w (row u a h m r) (fun i => slot c.w c.d (i+c.phase (u+a) r))
  else 0

theorem list_cut (hc : Sound c) (hh : 0 < h) (hm : 0 < m) (a : Nat)
    (xs : List (Nat × Nat)) (hs : ∀ x ∈ xs, PageSpec u x.1 x.2) :
    chopped c (bank c.e c.l) u a (bars h m) xs =
      ((xs.map Prod.fst).map (bandCut c u a h m)).sum := by
  induction xs with
  | nil => simp [chopped]
  | cons x xs ih =>
    obtain ⟨r,z⟩ := x
    have hz : PageSpec u r z := hs _ (.head _)
    have tail := ih (fun x hx => hs _ (.tail _ hx))
    rw [chopped,List.map_cons,List.map_cons,List.sum_cons]
    change chopped _ _ _ _ _ xs + (if r % c.g = c.b then
      spread c.d c.e (((z >>> a) &&& bars h m) <<< c.phase (u+a) r) (bank c.e c.l)
      else 0) = bandCut c u a h m r + _
    rw [tail,add_comm,bandCut,spread_eq,cutword hz hh hm]
    have hsize : Width + c.w*c.d + c.w ≤ 280000 := by
      have hmul := Nat.mul_le_mul hc.whi hc.dhi
      have hw := hc.whi
      unfold Width
      omega
    have hS (i : Nat) (hi : i ∈ row u a h m r) : i < Width :=
      mem_range.mp (mem_filter.mp hi).1
    have hp : c.phase (u+a) r < c.d := Nat.mod_lt _ hc.dp
    rw [widen_ok hS hc.ep hc.ed hp hsize]
    rfl

def strip (c : Cfg) (u a h m : Nat) :=
  (pool c (u+a)).filter fun n => n < 30*(u+Width) ∧ ((n/30-(u+a))/h)%m = 0

theorem strip_fiber (c : Cfg) (u a h m r : Nat) (hr : r < 30) :
    (∑ n ∈ strip c u a h m with n % 30 = r, 2^(c.w*pos c (u+a) n)) =
      bandCut c u a h m r := by
  rw [bandCut]
  split
  next he =>
    refine sum_bij' (fun n _ => n/30-(u+a)) (fun i _ => 30*(u+a+i)+r) ?_ ?_ ?_ ?_ ?_
    · intro n hn
      rw [mem_filter,strip,mem_filter,mem_pool] at hn
      obtain ⟨⟨⟨⟨hl,hh⟩,hp,_⟩,hw,hm⟩,hrn⟩ := hn
      refine mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, ?_,hm⟩
      rwa [show 30*(u+a+(n/30-(u+a)))+r = n by omega]
    · intro i hi
      rw [row, mem_filter, mem_range] at hi
      obtain ⟨hi,hw,hp,hc⟩ := hi
      have hr' : (30*(u+a+i)+r)%30 = r := by omega
      rw [mem_filter,strip,mem_filter,mem_pool]
      refine ⟨⟨⟨⟨by omega,by omega⟩,hp,by rwa [hr']⟩,by omega,?_⟩,hr'⟩
      rwa [show (30*(u+a+i)+r)/30-(u+a) = i by omega]
    · intro n hn
      rw [mem_filter,strip,mem_filter,mem_pool] at hn
      omega
    · intro i hi
      omega
    · intro n hn
      rw [pos,(mem_filter.mp hn).2]
  next he =>
    apply sum_eq_zero
    intro n hn
    obtain ⟨hn1,rfl⟩ := mem_filter.mp hn
    exact False.elim (he (mem_pool.mp (mem_filter.mp hn1).1).2.2)

theorem projected (hc : Sound c) {xs : List (Nat × Nat)} (hv : Bands k xs)
    (hh : 0 < h) (hm : 0 < m) (a : Nat) :
    chopped c (bank c.e c.l) (offset k) a (bars h m) xs =
      atoms c.w (strip c (offset k) a h m) (pos c (offset k+a)) := by
  rw [list_cut hc hh hm a xs hv.2,hv.1,← List.sum_toFinset _ (by decide : allR.Nodup),atoms]
  have ok : ∀ n ∈ strip c (offset k) a h m, n % 30 ∈ allR.toFinset := by
    intro n hn
    have hr := mem_pool.mp (mem_filter.mp hn).1
    exact wheel_full hr.2.1 (by unfold offset at hr; omega)
  rw [← sum_fiberwise_of_maps_to (g:=fun n => n % 30) ok]
  refine sum_congr rfl fun r hr => (strip_fiber c _ _ _ _ _ ?_).symm
  simp only [allR,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hr
  omega

structure Period (c : Cfg) (h m : Nat) : Prop where
  hp : 0 < h
  mp : 0 < m
  room : h + c.B ≤ m*h
  step : c.B ∣ m*h

theorem decode {B : Nat} (hx : proper B h m = true) (hb : c.B = B) : Period c h m := by
  subst B
  rw [proper,decide_eq_true_eq] at hx
  exact ⟨hx.1,hx.2.1,hx.2.2.1,Nat.dvd_of_mod_eq_zero hx.2.2.2⟩

def stride (c : Cfg) (h m : Nat) := m*h/c.w

lemma Period.eq (hp : Period c h m) : c.w*stride c h m = m*h :=
  Nat.mul_div_cancel' (dvd_trans (dvd_mul_right _ c.d) hp.step)

lemma Period.pos (hp : Period c h m) : 0 < stride c h m := by
  have h₁ := hp.eq
  have h₂ := Nat.mul_pos hp.mp hp.hp
  by_contra! h
  rw [Nat.eq_zero_of_le_zero h,mul_zero] at h₁
  omega

lemma Period.dvd (hp : Period c h m) (hc : Sound c) : c.d ∣ stride c h m := by
  apply Nat.dvd_of_mul_dvd_mul_left hc.wp
  rw [hp.eq]
  exact hp.step

theorem located (hc : Sound c) (hp : Period c h m) (hn : n ∈ pool c u)
    {d : Nat} (hl : d*(m*h) ≤ n/30-u) (hr : n/30-u < d*(m*h)+h) :
    pos c u n / stride c h m = d := by
  have hpos := pos_bounds hc hn
  have hs := hp.room
  have hs' : c.w*(d*stride c h m) = d*(m*h) := by
    rw [mul_left_comm,hp.eq]
  apply Nat.div_eq_of_lt_le
  · apply Nat.le_of_mul_le_mul_left _ hc.wp
    rw [hs']
    exact hl.trans hpos.1
  · suffices hlt : c.w * pos c u n < c.w * ((d+1)*stride c h m) from Nat.lt_of_mul_lt_mul_left hlt
    rw [Nat.succ_mul,Nat.mul_add,hs',hp.eq]
    omega

theorem one_strip (hc : Sound c) (hp : Period c h m) (hn : n ∈ pool c u) (d : Nat) :
    ((n/30-u)/h)%m = 0 ∧ pos c u n / stride c h m = d ↔
      d*(m*h) ≤ n/30-u ∧ n/30-u < d*(m*h)+h := by
  let i := n/30-u
  constructor
  · rintro ⟨hm,hd⟩
    let e := i/h/m
    have eq : e*m = i/h := by
      exact Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hm)
    have hl : e*(m*h) ≤ i := by rw [← Nat.mul_assoc,eq]; exact Nat.div_mul_le_self _ _
    have hr : i < e*(m*h)+h := by
      rw [← Nat.mul_assoc,eq]
      have h1 := Nat.mod_lt i hp.hp
      have h2 := Nat.div_add_mod i h
      rw [Nat.mul_comm] at h2
      omega
    have he : e = d := (located hc hp hn hl hr).symm.trans hd
    exact he ▸ And.intro hl hr
  · rintro ⟨hl,hr⟩
    refine ⟨?_, located hc hp hn hl hr⟩
    have hd : (n/30-u)/h = d*m := by
      apply Nat.div_eq_of_lt_le
      · rwa [Nat.mul_assoc]
      · rwa [Nat.succ_mul,Nat.mul_assoc]
    rw [hd,Nat.mul_mod_left]

def edge (u h t : Nat) := 30*(u+min Width (t*h))
def rowCell (c : Cfg) (u h t j : Nat) :=
  (Ico (edge u h t) (edge u h (t+1))).filter fun n =>
    n.Prime ∧ n % c.q = c.atR j % c.q

theorem edge_mono (u h t : Nat) : edge u h t ≤ edge u h (t+1) := by
  unfold edge
  rw [Nat.succ_mul t h]
  omega

theorem cell_spec : n ∈ rowCell c u h t j ↔
    (30*(u+t*h) ≤ n ∧ n < 30*(u+t*h+h)) ∧ n < 30*(u+Width) ∧ n.Prime ∧
      n % c.q = c.atR j % c.q := by
  rw [rowCell,mem_filter,mem_Ico,edge,edge,Nat.succ_mul t h]
  constructor
  · rintro ⟨⟨h1,h2⟩,h3,h4⟩
    exact ⟨⟨by omega,by omega⟩,by omega,h3,h4⟩
  · rintro ⟨⟨h1,h2⟩,h3,h4,h5⟩
    exact ⟨⟨by omega,by omega⟩,h4,h5⟩

theorem stripe_cell (hc : Sound c) (hp : Period c h m) (hj : j < c.d) (u t : Nat) :
    let a := t%m*h
    (((strip c u a h m).filter fun n => pos c (u+a) n / stride c h m = t/m).filter
      fun n => pos c (u+a) n % c.d = j) = rowCell c u h t j := by
  intro a
  have eq : t*h = a + t/m*(m*h) := by
    unfold a
    rw [← Nat.mul_assoc (t/m),Nat.mul_comm (t/m) m,← Nat.add_mul,Nat.mod_add_div]
  ext n
  rw [mem_filter,mem_filter,strip,mem_filter,cell_spec]
  constructor
  · rintro ⟨⟨⟨hn,hw,hm⟩,he⟩,hg⟩
    have hh := (one_strip hc hp hn (t/m)).mp ⟨hm,he⟩
    obtain ⟨hr,hnp,_⟩ := mem_pool.mp hn
    have hl : pos c (u+a) n ≡ j [MOD c.d] := by
      rw [Nat.ModEq,Nat.mod_eq_of_lt hj];exact hg
    exact ⟨⟨by omega,by omega⟩,hw,hnp,(pos_class hc hn).symm.trans ((atR_mod hc).mpr hl)⟩
  · rintro ⟨hr,hw,h1,h2⟩
    have hn : n ∈ pool c (u+a) := in_pool hc ⟨by omega,by omega⟩ h1 h2
    have hv := (one_strip hc hp hn (t/m)).mpr ⟨by omega,by omega⟩
    have he := (atR_mod hc).mp ((pos_class hc hn).trans h2)
    rw [Nat.ModEq, Nat.mod_eq_of_lt hj] at he
    exact ⟨⟨⟨hn,hw,hv.1⟩,hv.2⟩,he⟩

def pieces (c : Cfg) (u h t j : Nat) := (rowCell c u h t j).card

theorem read_counts (hc : Sound c) (hp : Period c h m) {xs : List (Nat × Nat)}
    (hv : Bands k xs) (t : Nat) :
    counts (m*h) (M (h*m)) (M c.B)
      (chopped c (bank c.e c.l) (offset k) (t%m*h) (bars h m) xs) (t/m) =
        tiles c.w c.d (pieces c (offset k) h t) := by
  let d := t%m*h
  let S := strip c (offset k) d h m
  have hlen : S.card+1 < 2^c.w :=
    lt_of_le_of_lt (Nat.succ_le_succ (card_filter_le _ _)) (pool_small hc (offset k+d))
  rw [projected hc hv hp.hp hp.mp,Nat.mul_comm h m]
  have ht := counts_word (p:=pos c (offset k+d)) hlen hc.dp hp.pos (hp.dvd hc) (t/m)
  rw [hp.eq] at ht
  refine ht.trans (tiles_congr fun j hj => ?_)
  unfold freq pieces
  exact congrArg Finset.card (stripe_cell hc hp hj _ _)

def colorsRev (c : Cfg) (b : List (Nat × Nat)) (u h mask : Nat)
    (xs : List (Nat × Nat)) : Nat → List Nat
  | 0 => []
  | n+1 => chopped c b u (n*h) mask xs :: colorsRev c b u h mask xs n

theorem masks_eq {α : Type} (c : Cfg) (b : List (Nat × Nat)) (u h mask : Nat)
    (xs : List (Nat × Nat)) (m : Nat) (f : List Nat → α) :
    withMasks c b u h mask xs m f = f (colorsRev c b u h mask xs m) := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih =>
    change (force (chopped c b u (m*h) mask xs) fun z =>
      withMasks c b u h mask xs m (fun v => f (z::v))) = _
    rw [force_eq, ih, colorsRev]

theorem reverse_index (c : Cfg) (b : List (Nat × Nat)) (u h mask : Nat)
    (xs : List (Nat × Nat)) {m a : Nat} (ha : a < m) :
    (colorsRev c b u h mask xs m).getD (m-1-a) 0 = chopped c b u (a*h) mask xs := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [colorsRev]
    by_cases he : a=m
    · subst a
      rw [show m+1-1-m = 0 by omega]
      rfl
    · rw [show m+1-1-a = (m-1-a)+1 by omega,List.getD_cons_succ, ih (by omega)]

def foldRow (c : Cfg) (u h m : Nat) (xs : List (Nat × Nat))
    (start : Nat) (st : State) (n : Nat) : State :=
  sweep c u h m (M (h*m)) (M c.B) c.ones c.heads c.flag c.roots
    (colorsRev c (bank c.e c.l) u h (bars h m) xs m) start st n

theorem next_row (hc : Sound c) (hp : Period c h m) {xs : List (Nat × Nat)}
    (hv : Bands k xs) (a n : Nat) (st : State) :
    foldRow c (offset k) h m xs a st (n+1) =
    transition c.φ c.ones c.heads c.flag c.roots
      (edge (offset k) h (a+n)) (edge (offset k) h (a+n+1))
      (tiles c.w c.d (pieces c (offset k) h (a+n)))
      (foldRow c (offset k) h m xs a st n) := by
  let v := colorsRev c (bank c.e c.l) (offset k) h (bars h m) xs m
  let step := fun (s : State) =>
    force (a+n) fun j =>
    force (counts (m*h) (M (h*m)) (M c.B) (v.getD (m-1-j%m) 0) (j/m)) fun w =>
    force (edge (offset k) h j) fun A =>
    force (edge (offset k) h (j+1)) fun U =>
      transition c.φ c.ones c.heads c.flag c.roots A U w s
  have he : foldRow c (offset k) h m xs a st (n+1) =
      step (foldRow c (offset k) h m xs a st n) := by
    change (match foldRow c (offset k) h m xs a st n with
       | ⟨l,r,o⟩ => step ⟨l,r,o⟩) = _
    cases foldRow c (offset k) h m xs a st n
    rfl
  rw [he]
  dsimp only [step,v]
  rw [force_eq,force_eq,force_eq,force_eq,reverse_index _ _ _ _ _ _ (Nat.mod_lt _ hp.mp)]
  rw [read_counts hc hp hv]

def portion (c : Cfg) (k : Nat) (xs : List (Nat × Nat)) (a n : Nat) (s : State) :=
  let h := width c k
  single c (bank c.e c.l) (offset k) h (colors c.B h)
    (M c.B) c.ones c.heads c.flag c.roots xs a n s

theorem portion_open {xs : List (Nat × Nat)} {s : State}
    (ho : (portion c k xs a n s).ok = true) :
    let h := width c k
    let m := colors c.B h
    Period c h m ∧ portion c k xs a n s = foldRow c (offset k) h m xs a s n := by
  intro h m
  unfold portion single at *
  dsimp only at *
  split at ho
  next hz =>
    rw [ite_eq_left hz,force_eq,force_eq,masks_eq]
    exact ⟨decode hz rfl,rfl⟩
  next => contradiction

theorem firstRun_eq (c : Cfg) (xs : List (Nat × Nat)) (a n : Nat) (s : State) :
    firstRun c xs a n s = portion c 0 xs a n s := by
  simp only [firstRun,force_eq,withBank_eq,portion]

theorem track_nil (c : Cfg) (k : Nat) (s : State) :
    track c k [] s = s := by simp only [track,force_eq,withBank_eq,run]

theorem track_cons (c : Cfg) (k : Nat) (x : List (Nat × Nat)) (xs : List (List (Nat × Nat))) (s : State) :
    track c k (x::xs) s = track c (k+1) xs (portion c k x 0 (batches (width c k)) s) := by
  simp only [track,force_eq,withBank_eq,run]
  change (match portion c k x 0 (batches (width c k)) s with
    | ⟨p,q,r⟩ => run c _ _ _ _ _ _ _ xs ⟨p,q,r⟩) = _
  cases portion c k x 0 (batches (width c k)) s
  rfl
end
end G018Weave

#print axioms G018Weave.next_row
#print axioms G018Weave.read_counts
#print axioms G018Weave.portion_open
#print axioms G018Weave.track_cons
