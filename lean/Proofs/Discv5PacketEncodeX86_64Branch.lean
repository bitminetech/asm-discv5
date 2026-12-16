import Proofs.Discv5PacketEncodeX86_64Input
import Proofs.Discv5IPLANX86_64Steps

namespace Discv5.PacketEncode.X86_64
open X86
open Discv5.IPLAN.X86_64 (sub_zf_q)

set_option maxRecDepth 30000
set_option maxHeartbeats 2500000

variable {base : Val} {p : Children} {calls : CallWords} {s : Cpu} {i : Site}

theorem is_equal (a b : Val) (f : Flags) :
    Cc.e.eval (Flags.sub .q a b f) = decide (a = b) := by
  change (Flags.sub .q a b f).zf = _
  rw [sub_zf_q]
  apply Bool.eq_iff_iff.mpr
  simp

theorem is_different (a b : Val) (f : Flags) :
    Cc.ne.eval (Flags.sub .q a b f) = decide (a ≠ b) := by
  change (!(Flags.sub .q a b f).zf) = _
  rw [sub_zf_q]
  apply Bool.eq_iff_iff.mpr
  simp

theorem is_below (a b : Val) (f : Flags) :
    Cc.b.eval (Flags.sub .q a b f) = decide (a < b) := by
  change (Flags.sub .q a b f).cf = _
  simp [Flags.sub,Flags.subCF,Value.uval,BitVec.lt_def]

theorem is_higher (a b : Val) (f : Flags) :
    Cc.a.eval (Flags.sub .q a b f) = decide (b < a) := by
  change (!(Cc.b.eval (Flags.sub .q a b f)) && !(Cc.e.eval (Flags.sub .q a b f))) = _
  rw [is_below,is_equal]
  apply Bool.eq_iff_iff.mpr
  simp [BitVec.lt_def, ← BitVec.toNat_inj]
  omega

def compared (s : Cpu) (a b : Val) (len : Nat) : Cpu :=
  {s with flags := Flags.sub .q a b s.flags, rip := s.rip + BitVec.ofNat 64 len}
def selected (s : Cpu) (a b pc : Val) : Cpu :=
  {s with flags := Flags.sub .q a b s.flags, rip := pc}

def compareTrace (s : Cpu) (r : GPR) (n : Val) (cc : Cc) (delta : Val) (l m : Nat) :
    List (Cpu × Instr) :=
  [(s,⟨.bin .cmp .q (.reg r) (.imm n),l⟩),
   (compared s (s.regs.get r) n l,⟨.jcc cc delta,m⟩)]

theorem compare_branch (rel : Relocations base p calls) (start : Cursor base calls i s)
    (j k : Site) (r : GPR) (n : Val) (cc : Cc) (delta : Val) (l m : Nat) (take : Bool)
    (cmp : (instructions base p)[i.val]! = ⟨.bin .cmp .q (.reg r) (.imm n),l⟩)
    (branch : (instructions base p)[j.val]! = ⟨.jcc cc delta,m⟩)
    (test : cc.eval (Flags.sub .q (s.regs.get r) n s.flags) = take)
    (next : BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 l = BitVec.ofNat 64 offsets[j.val]!)
    (edge : BitVec.ofNat 64 offsets[j.val]! + BitVec.ofNat 64 m +
      (if take then delta else 0#64) = BitVec.ofNat 64 offsets[k.val]!)
    (canon : canonical (sitePC base k) = true) :
    let t := selected s (s.regs.get r) n (sitePC base k)
    Path base s (compareTrace s r n cc delta l m) t ∧ Cursor base calls k t := by
  let u := compared s (s.regs.get r) n l
  let t := selected s (s.regs.get r) n (sitePC base k)
  have mid : Cursor base calls j u := by
    refine ⟨start.live,?_,start.image⟩
    change s.rip + BitVec.ofNat 64 l = _
    rw [start.pc,sitePC,BitVec.add_assoc,next]
    rfl
  have first : step ⟨.bin .cmp .q (.reg r) (.imm n),l⟩ s = u := by
    rw [step_cmp_reg_imm .q r n start.live]
    simp [u,compared,Cpu.getReg,Value.trunc_q]
  have same : u.rip + BitVec.ofNat 64 m + (if take then delta else 0#64) = sitePC base k := by
    rw [mid.pc,sitePC,BitVec.add_assoc base,BitVec.add_assoc base,edge]
    rfl
  have effect : step ⟨.jcc cc delta,m⟩ u = t := by
    have condition : cc.eval u.flags = take := test
    have allowed (yes : cc.eval u.flags = true) :
        canonical (u.rip + BitVec.ofNat 64 m + delta) = true := by
      rw [condition] at yes
      rw [yes,if_pos rfl] at same
      rwa [same]
    rw [step_jcc cc delta mid.live allowed,condition]
    cases take
    · simp only [Bool.false_eq_true,if_false,BitVec.add_zero] at same
      change u.setRip (u.rip + BitVec.ofNat 64 m) = _
      rw [same]; rfl
    · change u.rip + BitVec.ofNat 64 m + delta = _ at same
      change u.setRip (u.rip + BitVec.ofNat 64 m + delta) = _
      rw [same]; rfl
  exact ⟨start.more rel cmp first (mid.more rel branch effect (.done _)),start.live,rfl,start.image⟩

end Discv5.PacketEncode.X86_64
