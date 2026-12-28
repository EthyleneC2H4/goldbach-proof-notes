import Bands
import Tally
/-! Arithmetic progression histograms for the shifted wheel. OpenAI GPT-6 and Codex. -/
namespace G018Wheel
noncomputable section
open Finset

theorem force_eq {α : Type} (x : Nat) (f : Nat → α) : force x f = f x := by
  cases x <;> rfl

theorem pow2_eq (k : Nat) : pow2 k = 2^k := by
  change (1 : ℕ) <<< k = _
  rw [Nat.shiftLeft_eq, one_mul]

theorem M_eq (k : Nat) : M k = 2^k-1 := by
  rw [M, Nat.shiftLeft_eq, one_mul]

def tiles (w n : Nat) (f : Nat → Nat) := ∑ i ∈ range n, f i * (2^w)^i

variable {w n k i j : Nat} {f g : Nat → Nat}

theorem tiles_succ (w n : Nat) (f : Nat → Nat) :
    tiles w (n+1) f = tiles w n f + f n * (2^w)^n :=
  sum_range_succ _ _

theorem tiles_add (w n : Nat) (f g : Nat → Nat) :
    tiles w n f + tiles w n g = tiles w n (fun i => f i + g i) := by
  simp only [tiles,add_mul,sum_add_distrib]

theorem tiles_mul (w n : Nat) (f : Nat → Nat) (a : Nat) :
    a * tiles w n f = tiles w n (fun i => a * f i) := by
  simp only [tiles,Finset.mul_sum,mul_assoc]

theorem tiles_congr (h : ∀ i < n, f i = g i) : tiles w n f = tiles w n g :=
  sum_congr rfl fun i hi => by rw [h i (mem_range.mp hi)]

theorem tiles_small (h : ∀ i < n, f i < 2^w) : tiles w n f < (2^w)^n := by
  induction n with
  | zero => simp [tiles]
  | succ n ih =>
    rw [tiles_succ,pow_succ]
    calc
      _ < (2^w)^n+f n*(2^w)^n :=
        Nat.add_lt_add_right (ih (fun i hi => h i (by omega))) _
      _ = (2^w)^n*(f n+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (h n (by omega))

theorem tiles_mod (h : ∀ i < n, f i < 2^w) (hk : k ≤ n) :
    tiles w n f % (2^w)^k = tiles w k f := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hk
  have he : tiles w (k+m) f = tiles w k f + tiles w m (fun i => f (k+i)) * (2^w)^k := by
    unfold tiles
    rw [sum_range_add,sum_mul]
    congr 1
    exact sum_congr rfl fun i _ => by rw [pow_add]; ring
  rw [he,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (tiles_small (fun i hi => h i (by omega)))]

theorem tiles_digit (h : ∀ i < n, f i < 2^w) (hi : i < n) :
    tiles w n f / (2^w)^i % 2^w = f i := by
  rw [← Nat.mod_mul_right_div_self,← pow_succ,tiles_mod h (show i+1 ≤ n from hi),tiles_succ,
    Nat.add_mul_div_right _ _ (by positivity),
    Nat.div_eq_of_lt (tiles_small (fun k (hk : k < i) => h k (by omega))),zero_add]

theorem tiles_bit (h : ∀ i < n, f i < 2^w) (hi : i < n) (hj : j < w) :
    (tiles w n f).testBit (w*i+j) = (f i).testBit j := by
  rw [add_comm, Nat.testBit_add,pow_mul]
  have hd := tiles_digit h hi
  have ht := congrArg (fun x : Nat => x.testBit j) hd
  rw [Nat.testBit_mod_two_pow,decide_eq_true hj,Bool.true_and] at ht
  exact ht

theorem tile_cases (hw : 0 < w) (h : ∀ i < n, f i < 2^w) (k : Nat) :
    (tiles w n f).testBit k = (decide (k/w < n) && (f (k/w)).testBit (k%w)) := by
  by_cases hi : k/w < n
  · rw [decide_eq_true hi,Bool.true_and, ← tiles_bit h hi (Nat.mod_lt k hw),Nat.div_add_mod]
  · rw [decide_eq_false hi,Bool.false_and]
    have hs := tiles_small h
    rw [← pow_mul] at hs
    rw [Nat.div_lt_iff_lt_mul hw,mul_comm n w] at hi
    exact Nat.testBit_lt_two_pow (hs.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))

theorem tiles_full (w n : Nat) :
    tiles w n (fun _ => M w) = M (w*n) := by
  induction n with
  | zero => simp [tiles,M_eq]
  | succ n ih =>
    rw [tiles_succ,ih,M_eq,M_eq,M_eq,Nat.mul_succ,pow_add,pow_mul]
    have h : 0 < 2^w := by positivity
    have h' : 0 < (2^w)^n := by positivity
    rw [Nat.sub_mul,one_mul,Nat.mul_comm (2^w) ((2^w)^n)]
    have hz := Nat.mul_le_mul_left ((2^w)^n) h
    omega

theorem tiles_ones (hw : 0 < w) (n : Nat) :
    M (w*n) / M w = tiles w n (fun _ => 1) := by
  have hm : 0 < M w := by
    rw [M_eq]
    have hl := Nat.lt_two_pow_self (n:=w)
    omega
  have he : M (w*n) = M w * tiles w n (fun _ => 1) := by
    rw [tiles_mul]
    simpa using (tiles_full w n).symm
  rw [he,Nat.mul_div_cancel_left _ hm]

theorem bars_eq {e : Nat} (hk : 0 < k) (he : 0 < e) :
    bars k e = tiles (k*e) (280000/(k*e)+1) (fun _ => M k) := by
  change M (k*e*(280000/(k*e)+1)) / M (k*e) * M k = _
  rw [tiles_ones (Nat.mul_pos hk he),mul_comm,tiles_mul]
  simp

theorem bar_bit {e : Nat} (hk : 0 < k) (he : 0 < e)
    (hi : k*i < 280000) (hj : j < k) :
    (bars k e).testBit (k*i+j) = decide (i%e = 0) := by
  have hke := Nat.mul_pos hk he
  have hmid : k*(i%e)+j < k*e := by
    have hh := Nat.mul_le_mul_left k (show i%e+1 ≤ e from Nat.mod_lt _ he)
    rw [Nat.mul_succ] at hh
    omega
  have ha : i/e < 280000/(k*e)+1 := by
    have hi' : k*i/(k*e) ≤ 280000/(k*e) := Nat.div_le_div_right (Nat.le_of_lt hi)
    rw [Nat.mul_div_mul_left _ _ hk] at hi'
    omega
  have hp : M k < 2^(k*e) := by
    have hz := Nat.pow_le_pow_right (by decide : 0 < 2) (show k ≤ k*e from
      Nat.le_mul_of_pos_right _ he)
    rw [M_eq]
    have hg : 0 < 2^k := by positivity
    omega
  have eq : k*i+j = k*e*(i/e)+(k*(i%e)+j) := by
    rw [← add_assoc,mul_assoc,← mul_add,Nat.div_add_mod]
  rw [bars_eq hk he,eq,tiles_bit (fun _ _ => hp) ha hmid,M_eq,Nat.testBit_two_pow_sub_one]
  apply decide_eq_decide.mpr
  constructor
  · intro ht
    by_contra hne
    have ht' := Nat.le_mul_of_pos_right k (show 0 < i%e by omega)
    omega
  · intro h
    simpa [h] using hj

theorem bars_select {e : Nat} (hk : 0 < k) (he : 0 < e)
    (hn : k*n ≤ 280000) (h : ∀ i < n, f i < 2^k) :
    (tiles k n f &&& bars k e) = tiles k n (fun i => if i%e = 0 then f i else 0) := by
  have hh : ∀ i < n, (if i%e = 0 then f i else 0) < 2^k := by
    intro i hi
    split
    · exact h i hi
    · exact Nat.two_pow_pos _
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_and,tile_cases hk h, tile_cases hk hh]
  by_cases hi : t/k < n
  · have hlt := (Nat.mul_lt_mul_of_pos_left hi hk).trans_le hn
    have heq := bar_bit hk he hlt (Nat.mod_lt t hk)
    rw [Nat.div_add_mod] at heq
    rw [heq]
    by_cases h0 : t/k%e = 0 <;> simp [h0]
  · simp [hi]

def atoms (k : Nat) (S : Finset Nat) (p : Nat → Nat) := ∑ i ∈ S, 2^(k*p i)
def freq (S : Finset Nat) (p : Nat → Nat) (i : Nat) := (S.filter fun a => p a = i).card

theorem atoms_tiles {S : Finset Nat} {p : Nat → Nat} (hp : ∀ i ∈ S, p i < n) :
    atoms k S p = tiles k n (freq S p) := by
  unfold atoms
  rw [← Finset.sum_fiberwise_of_maps_to (g:=p) (t:=range n)
    (fun i hi => mem_range.mpr (hp i hi))]
  refine sum_congr rfl fun i _ => ?_
  calc
    _ = ∑ _a ∈ S with p _a = i, (2^k)^i := by
      refine sum_congr rfl fun a ha => ?_
      rw [pow_mul, (mem_filter.mp ha).2]
    _ = _ := by rw [sum_const,smul_eq_mul]; rfl

theorem atom_select {S : Finset Nat} {p : Nat → Nat} {e : Nat}
    (hk : 0 < k) (he : 0 < e)
    (hp : ∀ i ∈ S, k*p i+k ≤ 280000)
    (hf : ∀ i, freq S p i < 2^k) :
    (atoms k S p &&& bars k e) = atoms k (S.filter fun a => p a % e = 0) p := by
  let n := 280000/k
  have hn : k*n ≤ 280000 := Nat.mul_div_le _ _
  have h : ∀ i ∈ S, p i < n := by
    intro i hi
    apply Nat.le_div_iff_mul_le hk |>.mpr
    rw [Nat.succ_mul,mul_comm (p i)]
    exact hp i hi
  rw [atoms_tiles h,bars_select hk he hn (fun i _ => hf i),
    atoms_tiles (n:=n) (fun a ha => h a (mem_filter.mp ha).1)]
  refine tiles_congr fun i _ => ?_
  unfold freq
  rw [filter_filter]
  by_cases hi : i%e = 0
  · rw [ite_eq_left hi]
    congr 1
    ext a
    simp only [mem_filter]
    exact ⟨fun ⟨ha,hp'⟩ => ⟨ha,by rw [hp']; exact hi,hp'⟩,
      fun ⟨ha,_,hp'⟩ => ⟨ha,hp'⟩⟩
  · rw [ite_eq_right hi,eq_comm,card_eq_zero,filter_eq_empty_iff]
    exact fun a _ ⟨h₀,h₁⟩ => hi (h₁ ▸ h₀)

theorem atom_shift (k d j : Nat) (S : Finset Nat) (p : Nat → Nat) :
    atoms k S p <<< (k*j*d) = atoms k S (fun i => p i + j*d) := by
  rw [Nat.shiftLeft_eq,atoms, sum_mul]
  exact sum_congr rfl fun i _ => by rw [← pow_add,mul_assoc k j,← Nat.mul_add]

variable {e d s : Nat}

theorem hop_injective (hc : e.Coprime d) {p j t : Nat} (hj : j < e) (ht : t < e)
    (h : (p+j*d)%e = (p+t*d)%e) : j = t := by
  have hm : p+j*d ≡ p+t*d [MOD e] := h
  have ha := hm.add_left_cancel'
  have hb : d*j ≡ d*t [MOD e] := by rw [mul_comm d j,mul_comm d t];exact ha
  exact (Nat.ModEq.cancel_left_of_coprime hc.gcd_eq_one hb).eq_of_lt_of_lt hj ht

theorem hop_exists (he : 0 < e) (hc : e.Coprime d) (p : Nat) :
    ∃ j < e, (p+j*d)%e = 0 := by
  let f : Fin e → Fin e := fun j => ⟨(p+j.val*d)%e, Nat.mod_lt _ he⟩
  have hf : Function.Injective f := fun a b h => Fin.ext
    (hop_injective (p:=p) hc a.isLt b.isLt (congrArg Fin.val h))
  obtain ⟨i,hi⟩ := Finite.surjective_of_injective hf ⟨0,he⟩
  exact ⟨i.val,i.isLt,congrArg Fin.val hi⟩

def hop (e d p : Nat) := if h : ∃ j < e, (p+j*d)%e = 0 then h.choose else 0
def slot (e d p : Nat) := (p+hop e d p*d)/e

theorem hop_spec (he : 0 < e) (hc : e.Coprime d) (p : Nat) :
    hop e d p < e ∧ (p+hop e d p*d)%e = 0 := by
  have h := hop_exists he hc p
  rw [hop,dite_eq_left h]
  exact h.choose_spec

theorem slot_spec (he : 0 < e) (hc : e.Coprime d) (p : Nat) :
    e*slot e d p = p+hop e d p*d :=
  Nat.mul_div_cancel' (Nat.dvd_iff_mod_eq_zero.mpr (hop_spec he hc p).2)

theorem slot_unique (he : 0 < e) (hc : e.Coprime d) {p r : Nat} (hj : j < e)
    (hr : e*r = p+j*d) : slot e d p = r := by
  have h := hop_spec he hc p
  have hj' : hop e d p = j := hop_injective (p:=p) hc h.1 hj (by rw [h.2,← hr,Nat.mul_mod_right])
  apply Nat.eq_of_mul_eq_mul_left he
  rw [slot_spec he hc,hj',hr]

theorem slot_mul (hk : 0 < k) (he : 0 < e) (ha : k.Coprime d) (hb : e.Coprime d)
    (p : Nat) : slot (k*e) d p = slot e d (slot k d p) := by
  have hj := (hop_spec hk ha p).1
  have ht := (hop_spec he hb (slot k d p)).1
  have hm := Nat.mul_le_mul_left k ht
  rw [Nat.mul_succ] at hm
  apply slot_unique (j:= hop k d p + k*hop e d (slot k d p)) (Nat.mul_pos hk he)
    (ha.mul_left hb) (by omega)
  rw [Nat.mul_assoc k e, slot_spec he hb, Nat.mul_add k, slot_spec hk ha]
  ring

theorem slot_freq (hk : 0 < k) (hc : k.Coprime d) (S : Finset Nat) (s d' i : Nat) :
    freq S (fun a => slot k d (a+s)+d') i ≤ k := by
  rw [freq]
  refine le_trans ?_ (le_of_eq (card_range k))
  apply card_le_card_of_injOn (fun a => hop k d (a+s))
  · exact fun a _ => mem_range.mpr (hop_spec hk hc _).1
  · intro a ha b hb he
    have heq : hop k d (a+s) = hop k d (b+s) := he
    have ha' := (mem_filter.mp ha).2
    have hb' := (mem_filter.mp hb).2
    have hslot : slot k d (a+s) = slot k d (b+s) := Nat.add_right_cancel (ha'.trans hb'.symm)
    have e1 := slot_spec hk hc (a+s)
    rw [heq,hslot,slot_spec hk hc] at e1
    omega

theorem fragments_sum (k d e z m : Nat) :
    fragments k d z m e = ∑ j ∈ range e, ((z <<< (k*j*d)) &&& m) := by
  induction e with
  | zero => simp [fragments]
  | succ e ih =>
    rw [sum_range_succ, ← ih]
    rfl

theorem frag_bound (hk : 0 < k) (hc : k.Coprime d) (hs : s < d)
    (hi : i < Width) (hj : j < e) :
    k*(slot k d (i+s)+j*d)+k ≤ Width + k*e*d + k := by
  rw [Nat.mul_add, slot_spec hk hc,← Nat.mul_assoc k j]
  have hp := (hop_spec hk hc (i+s)).1
  have ha := Nat.mul_le_mul_left k hj
  rw [Nat.mul_succ] at ha
  have hb := Nat.mul_le_mul_right d (show hop k d (i+s)+1+k*j ≤ k*e by omega)
  rw [Nat.add_mul, Nat.add_mul, Nat.one_mul] at hb
  omega

theorem fragments_ok {S : Finset Nat} (hS : ∀ i ∈ S, i < Width)
    (hk : 0 < k) (he : 0 < e) (hc : k.Coprime d) (hd : e.Coprime d) (hs : s < d)
    (hsize : Width + k*e*d+k ≤ 280000) :
    fragments k d (atoms k S fun i => slot k d (i+s)) (bars k e) e =
      atoms (k*e) S (fun i => slot (k*e) d (i+s)) := by
  let p (i : Nat) := slot k d (i+s)
  rw [fragments_sum]
  calc
    _ = ∑ j ∈ range e, ∑ i ∈ S,
        if (p i+j*d)%e = 0 then 2^(k*(p i+j*d)) else 0 := by
      refine sum_congr rfl fun j hj => ?_
      rw [atom_shift,atom_select hk he _ _,atoms,sum_filter]
      · intro i hi
        exact (frag_bound hk hc hs (hS i hi) (mem_range.mp hj)).trans hsize
      · intro i
        exact (slot_freq hk hc S s (j*d) i).trans_lt Nat.lt_two_pow_self
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      have hh := hop_spec he hd (p i)
      rw [sum_eq_single (hop e d (p i))]
      · dsimp only
        rw [ite_eq_left hh.2,slot_mul hk he hc hd,Nat.mul_assoc,slot_spec he hd]
      · intro j hj hne
        exact ite_eq_right (fun h => hne (hop_injective (p:=p i) hd (mem_range.mp hj) hh.1
          (h.trans hh.2.symm)))
      · exact fun hn => False.elim (hn (mem_range.mpr hh.1))

theorem widen_ok {S : Finset Nat} (hS : ∀ i ∈ S, i < Width)
    (he : 0 < e) (hd : e.Coprime d) (hs : s < d)
    (hn : Width + e^n*d+e^n ≤ 280000) :
    widen d e (atoms 1 S (fun i => i+s)) n =
      atoms (e^n) S (fun i => slot (e^n) d (i+s)) := by
  induction n with
  | zero =>
    have heq : ∀ i, slot 1 d i = i := fun i =>
      slot_unique (j:=0) (by decide) (by simp) (by decide) (by simp)
    simp [heq, widen]
  | succ n ih =>
    rw [pow_succ] at hn ⊢
    have ha := Nat.le_mul_of_pos_right (e^n) he
    have hb := Nat.mul_le_mul_right d ha
    change (force (widen d e _ n) fun x =>
      force (bars (e^n) e) fun m => fragments (e^n) d x m e) = _
    rw [force_eq,force_eq,ih (by omega)]
    exact fragments_ok hS (pow_pos he n) he (hd.pow_left n) hd hs (by omega)

def band (u r : Nat) := (range Width).filter (fun i => (30*(u+i)+r).Prime)

theorem band_lt {u r a : Nat} (ha : a ∈ band u r) : a < Width :=
  mem_range.mp (mem_filter.mp ha).1

theorem band_word {z u r : Nat} (h : PageSpec u r z) (s : Nat) :
    z <<< s = atoms 1 (band u r) (fun i => i+s) := by
  have he : z = tiles 1 Width (fun i => if i ∈ band u r then 1 else 0) := by
    apply Nat.eq_of_testBit_eq
    intro i
    have hsmall : ∀ i < Width, (if i ∈ band u r then 1 else 0) < 2^1 := by
      intro a _
      split <;> decide
    rw [tile_cases (by decide) hsmall]
    apply Bool.eq_iff_iff.mpr
    rw [h i, Bool.and_eq_true,decide_eq_true_eq,Nat.div_one,Nat.mod_one,Nat.testBit_zero]
    by_cases hi : i ∈ band u r
    · have hh := mem_filter.mp hi
      simp [hi,mem_range.mp hh.1,hh.2]
    · rw [ite_eq_right hi]
      simpa [band] using hi
  rw [Nat.shiftLeft_eq,he,tiles,sum_mul]
  conv_rhs => unfold atoms band; rw [sum_filter]
  refine sum_congr rfl fun i hi => ?_
  by_cases hpr : (30*(u+i)+r).Prime
  · have hm : i ∈ band u r := mem_filter.mpr ⟨hi,hpr⟩
    simp [hm,hpr,pow_add]
  · have hm : i ∉ band u r := by simp [band,hpr]
    simp [hm,hpr]

-- Structural hypotheses checked for each profile.
structure Sound (c : Cfg) : Prop where
  qlo : 3 ≤ c.q
  qhi : c.q ≤ 105
  gp : 0 < c.g
  gd : c.g ∣ 30
  gq : c.g*c.d = c.q
  dp : 0 < c.d
  dhi : c.d ≤ 105
  blt : c.b < c.g
  inv : (30/c.g)*c.v ≡ 1 [MOD c.d]
  ep : 0 < c.e
  ed : c.e.Coprime c.d
  wlo : 64 ≤ c.w
  whi : c.w ≤ 125
  hp : 0 < c.h
  bh : c.B ∣ c.h
  phi : c.φ = c.q.totient

def pos (c : Cfg) (u n : Nat) :=
  slot c.w c.d (n/30-u+c.phase u (n%30))

def bandValue (c : Cfg) (u r : Nat) :=
  if r%c.g = c.b then atoms c.w (band u r) (fun i => slot c.w c.d (i+c.phase u r)) else 0

theorem chartSum_ok {c : Cfg} (hc : Sound c) (u : Nat) (xs : List (Nat × Nat))
    (h : ∀ x ∈ xs, PageSpec u x.1 x.2) :
    chartSum c u xs = ((xs.map Prod.fst).map (bandValue c u)).sum := by
  obtain ⟨hq,hq',hg,hg',hgq,hd,hd',hb,hv,he,he',hw,hw',_,_,_⟩ := hc
  induction xs with
  | nil => simp [chartSum]
  | cons x xs ih =>
    obtain ⟨r,z⟩ := x
    have hz : PageSpec u r z := h _ (.head _)
    have hh := ih (fun x hx => h x (.tail _ hx))
    rw [chartSum,List.map_cons,List.map_cons,List.sum_cons]
    change chartSum c u xs + (if r%c.g = c.b then
      widen c.d c.e (z <<< c.phase u r) c.l else 0) = bandValue c u r + _
    rw [hh,add_comm,bandValue,band_word hz]
    have hs : c.phase u r < c.d := Nat.mod_lt _ hd
    have hsize : Width + c.w*c.d + c.w ≤ 280000 := by
      have hmul := Nat.mul_le_mul hw' hd'
      unfold Width
      omega
    rw [widen_ok (fun i hi => band_lt hi) he he' hs hsize]
    rfl


def pool (c : Cfg) (u : Nat) := (Ico (30*u) (30*(u+Width))).filter
  (fun n => n.Prime ∧ n%30%c.g = c.b)

theorem mem_pool {c : Cfg} {u n : Nat} : n ∈ pool c u ↔
    (30*u ≤ n ∧ n < 30*(u+Width)) ∧ n.Prime ∧ n%30%c.g = c.b := by
  simp [pool]

theorem wheel_full {p : ℕ} (hp : p.Prime) (h : 5 < p) : p%30 ∈ allR.toFinset := by
  have hc : p.Coprime 30 := by
    rw [hp.coprime_iff_not_dvd]
    intro hd
    have ht := Nat.le_of_dvd (by decide : 0 < 30) hd
    interval_cases p <;> first | exact (by decide : ¬Nat.Prime _) hp | exact (by decide : ¬ _ ∣ 30) hd
  have h' : (p%30).Coprime 30 := by
    rw [Nat.coprime_iff_gcd_eq_one,← Nat.gcd_rec 30 p]
    exact hc.symm.gcd_eq_one
  have all : ∀ i : Fin 30, i.val.Coprime 30 → i.val ∈ allR.toFinset := by decide
  exact all ⟨p%30,Nat.mod_lt _ (by decide)⟩ h'

theorem pool_fiber (c : Cfg) (u r : Nat) (hr : r < 30) :
    (∑ n ∈ pool c u with n%30 = r, 2^(c.w*pos c u n)) = bandValue c u r := by
  rw [bandValue]
  split
  next he =>
    refine sum_bij' (fun n _ => n/30-u) (fun i _ => 30*(u+i)+r) ?_ ?_ ?_ ?_ ?_
    · intro n hn
      obtain ⟨hn,hrn⟩ := mem_filter.mp hn
      obtain ⟨⟨hl,hh⟩,hp,_⟩ := mem_pool.mp hn
      exact mem_filter.mpr ⟨mem_range.mpr (by omega), by rwa [show 30*(u+(n/30-u))+r = n by omega]⟩
    · intro i hi
      obtain ⟨hi,hp⟩ := mem_filter.mp hi
      rw [mem_range] at hi
      have hm : (30*(u+i)+r)%30 = r := by omega
      exact mem_filter.mpr ⟨mem_pool.mpr ⟨⟨by omega,by omega⟩,hp,by rwa [hm]⟩,hm⟩
    · intro n hn
      rw [mem_filter,mem_pool] at hn
      omega
    · intro i hi
      omega
    · intro n hn
      rw [pos,(mem_filter.mp hn).2]
  next he =>
    apply sum_eq_zero
    intro n hn
    obtain ⟨hn1,rfl⟩ := mem_filter.mp hn
    exact False.elim (he (mem_pool.mp hn1).2.2)

theorem chart_atoms {c : Cfg} (hc : Sound c) {k : Nat} {xs : List (Nat × Nat)}
    (h : Bands k xs) :
    chartSum c (offset k) xs = atoms c.w (pool c (offset k)) (pos c (offset k)) := by
  rw [chartSum_ok hc _ xs h.2,h.1,← List.sum_toFinset _ (by decide : allR.Nodup),atoms]
  have hm : ∀ n ∈ pool c (offset k), n%30 ∈ allR.toFinset := by
    intro n hn
    rw [mem_pool] at hn
    exact wheel_full hn.2.1 (by unfold offset at hn; omega)
  rw [← sum_fiberwise_of_maps_to (g:=fun n => n%30) hm]
  refine sum_congr rfl fun r hr => (pool_fiber c _ _ ?_).symm
  simp only [allR,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hr
  omega

variable {c : Cfg} {u a : Nat}
lemma Sound.wp (hc : Sound c) : 0 < c.w := lt_of_lt_of_le (by decide) hc.wlo
lemma Sound.wd (hc : Sound c) : c.w.Coprime c.d := hc.ed.pow_left _
lemma Sound.bp (hc : Sound c) : 0 < c.B := Nat.mul_pos hc.wp hc.dp
lemma Sound.Bhi (hc : Sound c) : c.B ≤ 13125 := Nat.mul_le_mul hc.whi hc.dhi
lemma Sound.phip (hc : Sound c) : 0 < c.φ := by
  rw [hc.phi]
  exact Nat.totient_pos.mpr (lt_of_lt_of_le (by decide) hc.qlo)
lemma Sound.qdiv (hc : Sound c) : c.q ∣ 30*c.d := by
  rw [← hc.gq]
  exact mul_dvd_mul hc.gd (dvd_refl _)

theorem atR_mod (hc : Sound c) {s t : Nat} :
    c.atR s ≡ c.atR t [MOD c.q] ↔ s ≡ t [MOD c.d] := by
  constructor
  · intro h
    have hz : 30*(c.w*s) ≡ 30*(c.w*t) [MOD c.q] := (Nat.ModEq.add_right_cancel' c.b h)
    rw [← hc.gq] at hz
    have hu : (30/c.g)*(c.w*s) ≡ (30/c.g)*(c.w*t) [MOD c.d] := by
      apply Nat.ModEq.mul_left_cancel' hc.gp.ne'
      rwa [← mul_assoc c.g (30/c.g),← mul_assoc c.g (30/c.g),Nat.mul_div_cancel' hc.gd]
    have hv := hu.mul_left c.v
    rw [← mul_assoc c.v (30/c.g),← mul_assoc c.v (30/c.g),mul_comm c.v (30/c.g)] at hv
    have hw := ((hc.inv.mul_right (c.w*s)).symm.trans hv).trans (hc.inv.mul_right (c.w*t))
    rw [one_mul,one_mul] at hw
    exact Nat.ModEq.cancel_left_of_coprime hc.wd.symm.gcd_eq_one hw
  · intro h
    exact (((h.mul_left c.w).mul_left' 30).of_dvd hc.qdiv).add_right c.b

theorem pos_bounds (hc : Sound c) (_hn : n ∈ pool c u) :
    n/30-u ≤ c.w * pos c u n ∧ c.w * pos c u n < n/30-u + c.B := by
  let x := n/30-u+c.phase u (n%30)
  have h1 := (hop_spec hc.wp hc.wd x).1
  have h2 := Nat.mul_le_mul_right c.d h1
  have h3 : c.phase u (n%30) < c.d := Nat.mod_lt _ hc.dp
  rw [Nat.succ_mul] at h2
  change n/30-u ≤ c.w * slot c.w c.d x ∧ c.w * slot c.w c.d x < n/30-u + c.w*c.d
  rw [slot_spec hc.wp hc.wd]
  unfold x at *
  omega

theorem pos_class (hc : Sound c) (hn : n ∈ pool c u) :
    c.atR (pos c u n) ≡ n [MOD c.q] := by
  let r := n%30
  let i := n/30-u
  have hi := mem_pool.mp hn
  have hi' : i+u = n/30 := by unfold i;omega
  have hc' : c.w*pos c u n ≡ i+c.phase u r [MOD c.d] := by
    rw [pos,slot_spec hc.wp hc.wd]
    exact (show i+c.phase u r+hop c.w c.d (i+c.phase u r)*c.d ≡ i+c.phase u r [MOD c.d]
      by rw [Nat.ModEq,Nat.add_mul_mod_self_right])
  have hphase := (Nat.mod_modEq (u+r/c.g*c.v) c.d).add_left i
  have hz := hc'.trans hphase
  rw [← add_assoc,hi'] at hz
  have hm := ((hz.mul_left' 30).of_dvd hc.qdiv).add_right c.b
  refine hm.trans ?_
  have htail := (hc.inv.mul_left' c.g).mul_right (r/c.g)
  rw [hc.gq,← mul_assoc c.g _ c.v,Nat.mul_div_cancel' hc.gd,mul_one] at htail
  have htail' := (htail.add_right c.b).add_left (30*(n/30))
  rw [show c.b = r%c.g from hi.2.2.symm, Nat.div_add_mod] at htail'
  rw [show 30*(n/30)+r = n from Nat.div_add_mod _ _] at htail'
  convert htail' using 1
  · rw [hi.2.2.symm]; unfold r;ring

theorem atoms_bound (hn : 0 < n) {S : Finset Nat} {p : Nat → Nat} (hp : ∀ a ∈ S, p a < n)
    (hs : S.card+1 < 2^w) : atoms w S p < M (w*n) := by
  rw [M_eq,pow_mul]
  obtain _|n := n
  · omega
  · rw [pow_succ,mul_comm _ (2^w)]
    have hu : atoms w S p ≤ S.card * (2^w)^n :=
      calc
        _ ≤ ∑ _a ∈ S, (2^w)^n := by
          apply sum_le_sum
          intro i hi
          rw [pow_mul]
          exact Nat.pow_le_pow_right (by positivity) (Nat.le_of_lt_succ (hp i hi))
        _ = _ := by rw [sum_const,smul_eq_mul]
    have hu' := Nat.mul_le_mul_right ((2^w)^n) hs
    rw [Nat.succ_mul, Nat.succ_mul] at hu'
    have hz : 0 < (2^w)^n := by positivity
    omega

theorem atoms_lt {S : Finset Nat} {p : Nat → Nat} (hp : ∀ a ∈ S, p a < n)
    (hs : S.card+1 < 2^w) : atoms w S p < 2^(w*n) := by
  by_cases h : n = 0
  · have he : S = ∅ := eq_empty_of_forall_notMem (fun a ha => by have := hp a ha;omega)
    simp [he,atoms,h]
  · have hz := atoms_bound (by omega) hp hs
    rw [M_eq] at hz
    omega

theorem atoms_mod {S : Finset Nat} {p : Nat → Nat}
    (hs : S.card+1 < 2^w) (n : Nat) :
    atoms w S p % 2^(w*n) = atoms w (S.filter fun a => p a < n) p := by
  have he := sum_filter_add_sum_filter_not S (fun a => p a < n) (fun a => (2:Nat)^(w*p a))
  have hd : 2^(w*n) ∣ ∑ a ∈ S with ¬p a < n, (2:Nat)^(w*p a) := by
    refine dvd_sum fun a ha => pow_dvd_pow _ ?_
    exact Nat.mul_le_mul_left _ (le_of_not_gt (mem_filter.mp ha).2)
  have hl : atoms w (S.filter fun a => p a < n) p < 2^(w*n) :=
    atoms_lt (fun a ha => (mem_filter.mp ha).2)
      (lt_of_le_of_lt (Nat.succ_le_succ (card_filter_le _ _)) hs)
  rw [atoms,← he,Nat.add_mod,Nat.mod_eq_zero_of_dvd hd,add_zero,Nat.mod_mod]
  exact Nat.mod_eq_of_lt hl

theorem window {S : Finset Nat} {p : Nat → Nat} (hs : S.card+1 < 2^w)
    (hk : 0 < k) (t : Nat) :
    ((atoms w S p >>> (t*(w*k))) &&& M (w*k)) =
      atoms w (S.filter fun a => p a/k = t) (fun i => p i - t*k) := by
  rw [M_eq,Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow,
    ← Nat.mod_mul_right_div_self, ← pow_add, show t*(w*k)+w*k = w*((t+1)*k) by ring,atoms_mod hs]
  let T := S.filter (fun a => p a < (t+1)*k)
  have he : atoms w T p = atoms w (T.filter fun a => p a < t*k) p +
      atoms w (S.filter fun a => p a/k = t) (fun i => p i-t*k) * 2^(t*(w*k)) := by
    rw [atoms,← sum_filter_add_sum_filter_not T (fun a => p a < t*k)]
    congr 1
    have hsets : (T.filter fun a => ¬p a < t*k) = S.filter (fun a => p a/k = t) := by
      ext a
      simp only [T,mem_filter]
      rw [← Nat.div_lt_iff_lt_mul hk,← Nat.div_lt_iff_lt_mul hk,and_assoc]
      apply and_congr_right; intro _
      omega
    rw [hsets,atoms,sum_mul]
    refine sum_congr rfl fun a ha => ?_
    have ha' := (mem_filter.mp ha).2
    have hle : t*k ≤ p a := (Nat.le_div_iff_mul_le hk).mp ha'.ge
    rw [← pow_add,show t*(w*k) = w*(t*k) by ring,← Nat.mul_add,Nat.sub_add_cancel hle]
  have hlt : atoms w (T.filter fun a => p a < t*k) p < 2^(t*(w*k)) := by
    rw [show t*(w*k) = w*(t*k) by ring]
    exact atoms_lt (fun a ha => (mem_filter.mp ha).2)
      (lt_of_le_of_lt (Nat.succ_le_succ ((card_filter_le _ _).trans (card_filter_le _ _))) hs)
  rw [he, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlt,zero_add]


lemma pow_fold (_hd : 0 < d) (w n : Nat) :
    2^(w*n) ≡ 2^(w*(n%d)) [MOD M (w*d)] := by
  have h : 2^(w*d) ≡ 1 [MOD M (w*d)] := by
    symm
    exact (Nat.modEq_iff_dvd' (Nat.two_pow_pos _)).mpr (by rw [M_eq])
  have h' := h.pow (n/d)
  rw [one_pow, ← pow_mul] at h'
  have h'' := h'.mul_right (2^(w*(n%d)))
  rw [one_mul,← pow_add,mul_assoc,← mul_add,Nat.div_add_mod] at h''
  exact h''

theorem atoms_fold {S : Finset Nat} {p : Nat → Nat}
    (hs : S.card+1 < 2^w) (hd : 0 < d) :
    atoms w S p % M (w*d) = atoms w S (fun a => p a%d) := by
  have he : atoms w S p ≡ atoms w S (fun a => p a%d) [MOD M (w*d)] := by
    unfold atoms
    induction S using Finset.induction_on with
    | empty => simp [Nat.ModEq]
    | @insert a t ha ih =>
      rw [sum_insert ha,sum_insert ha]
      exact (pow_fold hd w (p a)).add (ih (lt_of_le_of_lt (Nat.succ_le_succ
        (card_le_card (subset_insert a _))) hs))
  exact (show _ = _ % M (w*d) from he).trans
    (Nat.mod_eq_of_lt (atoms_bound hd (fun i _ => Nat.mod_lt (p i) hd) hs))

theorem counts_word {S : Finset Nat} {p : Nat → Nat}
    (hs : S.card+1 < 2^w) (hd : 0 < d) (hk : 0 < k) (hdk : d ∣ k) (t : Nat) :
    counts (w*k) (M (w*k)) (M (w*d)) (atoms w S p) t =
      tiles w d (freq (S.filter fun a => p a/k = t) (fun i => p i%d)) := by
  change ((((atoms w S p) >>> (t*(w*k))) &&& M (w*k)) % M (w*d)) = _
  rw [window hs hk,atoms_fold
    (lt_of_le_of_lt (Nat.succ_le_succ (card_filter_le _ _)) hs) hd,
    ← atoms_tiles (n:=d) (fun i _ => Nat.mod_lt (p i) hd)]
  refine sum_congr rfl fun i hi => ?_
  have hle : t*k ≤ p i :=
    (Nat.le_div_iff_mul_le hk).mp (mem_filter.mp hi).2.ge
  have hdv : d ∣ t*k := dvd_mul_of_dvd_right hdk _
  have he : (p i-t*k)%d = p i%d :=
    (Nat.modEq_iff_dvd' (Nat.sub_le (p i) (t*k))).mpr (by rwa [Nat.sub_sub_self hle])
  dsimp only
  rw [he]

def Cfg.K (c : Cfg) := c.h / c.w
lemma Sound.hK (hc : Sound c) : c.w*c.K = c.h :=
  Nat.mul_div_cancel' (dvd_trans (dvd_mul_right _ c.d) hc.bh)

lemma Sound.Kp (hc : Sound c) : 0 < c.K := by
  have h := hc.hK
  have hp := hc.hp
  by_contra! hn
  rw [Nat.eq_zero_of_le_zero hn,mul_zero] at h
  omega

lemma Sound.dK (hc : Sound c) : c.d ∣ c.K := by
  apply Nat.dvd_of_mul_dvd_mul_left hc.wp
  rw [hc.hK]
  exact hc.bh

theorem pool_small (hc : Sound c) (u : Nat) :
    (pool c u).card+1 < 2^c.w := by
  have hs : (pool c u).card ≤ 30*Width := by
    refine (card_filter_le _ _).trans ?_
    rw [Nat.card_Ico]
    omega
  exact lt_of_lt_of_le (lt_of_le_of_lt (Nat.succ_le_succ hs)
    (by decide : 30*Width+1 < 2^64)) (Nat.pow_le_pow_right (by decide) hc.wlo)

def batch (c : Cfg) (u t : Nat) := (pool c u).filter fun n => pos c u n/c.K = t
def tally (c : Cfg) (u t : Nat) := freq (batch c u t) (fun n => pos c u n%c.d)

theorem counts_ok (hc : Sound c) {xs : List (Nat × Nat)} (h : Bands k xs) (t : Nat) :
    counts c.h (M c.h) (M c.B) (chartSum c (offset k) xs) t =
      tiles c.w c.d (tally c (offset k) t) := by
  rw [chart_atoms hc h]
  have hg := counts_word (p:=pos c (offset k)) (pool_small hc (offset k)) hc.dp hc.Kp hc.dK t
  rwa [hc.hK] at hg
end
end G018Wheel
#print axioms G018Wheel.counts_ok
