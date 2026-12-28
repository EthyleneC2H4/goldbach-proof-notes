import Disks00
import Disks01
import Disks02
import Disks03
import Disks04
import Disks05
import Disks06
import Disks07
import Disks08
import Disks09
import Disks10
import Disks11
import Disks12
import Disks13
import Disks14
import Disks15
import Disks16
import Disks17
import Disks18
import Disks19
import Disks20
import Disks21
import Disks22
import Disks23
import Disks24
import Disks25
import Disks26
import Disks27
import Disks28
import Disks29
import Disks30
import Disks31
import Disks32
import Disks33
import Disks34
import Disks35
import Disks36
import Disks37
import Disks38
import Disks39
namespace G018Zero
def records := rows00 ++ rows01 ++ rows02 ++ rows03 ++ rows04 ++ rows05 ++ rows06 ++ rows07 ++ rows08 ++ rows09 ++ rows10 ++ rows11 ++ rows12 ++ rows13 ++ rows14 ++ rows15 ++ rows16 ++ rows17 ++ rows18 ++ rows19 ++ rows20 ++ rows21 ++ rows22 ++ rows23 ++ rows24 ++ rows25 ++ rows26 ++ rows27 ++ rows28 ++ rows29 ++ rows30 ++ rows31 ++ rows32 ++ rows33 ++ rows34 ++ rows35 ++ rows36 ++ rows37 ++ rows38 ++ rows39
set_option maxRecDepth 65536 in
theorem all_marks : records.all marked = true := by
  unfold records
  simp only [List.all_append,pass00,pass01,pass02,pass03,pass04,pass05,pass06,pass07,pass08,pass09,pass10,pass11,pass12,pass13,pass14,pass15,pass16,pass17,pass18,pass19,pass20,pass21,pass22,pass23,pass24,pass25,pass26,pass27,pass28,pass29,pass30,pass31,pass32,pass33,pass34,pass35,pass36,pass37,pass38,pass39,Bool.and_true]
#print axioms all_marks
end G018Zero
