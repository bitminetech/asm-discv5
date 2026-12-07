import Proofs.Discv5ShellSockaddrX86_64Fetch
import Proofs.Discv5IPLANX86_64Steps

namespace Discv5.ShellSockaddr.X86_64

open X86 Discv5.Baseline
open Discv5.Action.X86_64 (Access)
open Discv5.Zero.X86_64 (Grants)
open Discv5.Bucket.X86_64 (offset_in)

def At (profile : Profile) (off : Nat) (i : Instr) : Prop :=
  off < profile.image.length ∧ off ∈ profile.offsets ∧ decode (profile.image.drop off) = some i

instance (profile : Profile) (off : Nat) (i : Instr) : Decidable (At profile off i) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def plain (s : Cpu) (off width : Nat) : Access := ⟨sitePC s.rip off, width, none, none⟩
def reading (s : Cpu) (off width loc size : Nat) : Access :=
  ⟨sitePC s.rip off, width, some (input s + BitVec.ofNat 64 loc, size), none⟩
def writing (s : Cpu) (off width loc size : Nat) : Access :=
  ⟨sitePC s.rip off, width, none, some (output s + BitVec.ofNat 64 loc, size)⟩
def returning (s : Cpu) (off : Nat) : Access := ⟨sitePC s.rip off, 1, some (s.regs.rsp, 8), none⟩

def putReg (s : Cpu) (r : GPR) (value pc : Address) : Cpu :=
  { s with regs := s.regs.set r value, rip := pc }

def putMem (s : Cpu) (m : Mem) (pc : Address) : Cpu :=
  { s with mem := m, rip := pc }

theorem site_add (base : Address) (off len : Nat) :
    sitePC base off + BitVec.ofNat 64 len = sitePC base (off+len) := by
  unfold sitePC
  rw [BitVec.ofNat_add, BitVec.add_assoc]

theorem at_step {profile : Profile} {g : Grants} {s t u : Cpu} {off : Nat} {i : Instr} {event : Access}
    (entry : Entry profile g s) (cur : Cursor profile s off t) (hit : At profile off i)
    (semantics : step i t = u) (seen : observe t i = event) :
    Segment profile s.rip (continuation s) t [event] u := by
  rw [← seen]
  exact retire entry cur hit.1 hit.2.1 hit.2.2 semantics

def compare (s : Cpu) (r : GPR) (value pc : Address) : Cpu :=
  { s with flags := Flags.sub .q (s.regs.get r) value s.flags, rip := pc }

theorem cmp_branch {profile : Profile} {g : Grants} {s t : Cpu} {off taken : Nat}
    (entry : Entry profile g s) (cur : Cursor profile s off t) (r : GPR) (value : Address)
    (ahead : off+6 ≤ taken) (one : At profile off (cmp r value))
    (two : At profile (off+4) (branch (BitVec.ofNat 64 (taken-(off+6))))) (target : taken < profile.image.length) :
    let destination := if t.regs.get r = value then off+6 else taken
    let after := compare t r value (sitePC s.rip destination)
    Cursor profile s destination after ∧
      Segment profile s.rip (continuation s) t [plain s off 4, plain s (off+4) 2] after := by
  dsimp only
  let mid := compare t r value (sitePC s.rip (off+4))
  have pcMid : mid.rip = sitePC s.rip (off+4) := rfl
  have lhs : step (cmp r value) t = mid := by
    rw [cmp, step_cmp_reg_imm _ _ _ cur.live, cur.pc, site_add]
    simp [mid, compare, Cpu.getReg]
  have nextAddr : sitePC s.rip (off+4) + BitVec.ofNat 64 2 = sitePC s.rip (off+6) := by
    rw [site_add]
  have jumpAddr : sitePC s.rip (off+6) + BitVec.ofNat 64 (taken-(off+6)) = sitePC s.rip taken := by
    rw [site_add, show off+6+(taken-(off+6)) = taken by omega]
  have canonicalTarget : canonical (sitePC s.rip taken) = true :=
    (entry.codeGrant _ (offset_in entry.codeValid target)).2
  have rhs : step (branch (BitVec.ofNat 64 (taken-(off+6)))) mid =
      compare t r value (sitePC s.rip (if t.regs.get r = value then off+6 else taken)) := by
    unfold branch
    rw [step_jcc (s := mid) _ _ cur.live (fun _ => by rw [pcMid, nextAddr, jumpAddr]; exact canonicalTarget)]
    change { mid with rip := if Cc.ne.eval mid.flags = true then _ else _ } = _
    have zf : mid.flags.zf = (t.regs.get r == value) :=
      Discv5.IPLAN.X86_64.sub_zf_q _ _ _
    have test : Cc.ne.eval mid.flags = !(t.regs.get r == value) := by
      change (!mid.flags.zf : Bool) = _
      rw [zf]
    rw [test, pcMid, nextAddr, jumpAddr]
    by_cases same : t.regs.get r = value <;> simp [same, mid, compare]
  have first := at_step entry cur one lhs
    (show observe t (cmp r value) = plain s off 4 from congrArg (fun pc => (⟨pc, 4, none, none⟩ : Access)) cur.pc)
  have second := at_step entry ⟨pcMid, cur.live, cur.frame⟩ two rhs (by rfl)
  exact ⟨⟨rfl, cur.live, cur.frame⟩, first.append second⟩

theorem return_step {profile : Profile} {g : Grants} {s t : Cpu} {off : Nat}
    (entry : Entry profile g s) (cur : Cursor profile s off t) (hit : At profile off ⟨.ret, 1⟩)
    (stack : t.regs.rsp = s.regs.rsp) :
    let final := {t with regs := t.regs.set .rsp (s.regs.rsp + 8#64), rip := continuation s}
    Segment profile s.rip (continuation s) t [returning s off] final := by
  dsimp only
  have word : t.mem.readSize .q t.regs.rsp = continuation s := by
    rw [stack]
    unfold Mem.readSize continuation
    apply readN_from
    intro i fit
    exact unchanged_between cur.frame entry.stackApart _ (offset_in entry.stackValid fit)
  have sem : step ⟨.ret, 1⟩ t =
      {t with regs := t.regs.set .rsp (s.regs.rsp + 8#64), rip := continuation s} := by
    rw [step_ret_taken cur.live (by change canonical (t.mem.readSize .q t.regs.rsp) = true; rw [word]; exact entry.returnCanonical)]
    change { t with regs := t.regs.set .rsp (t.regs.rsp + 8#64), rip := t.mem.readSize .q t.regs.rsp } = _
    rw [word, stack]
  apply at_step entry cur hit sem
  change (⟨t.rip, 1, some (t.regs.rsp, 8), none⟩ : Access) = _
  rw [cur.pc, stack]
  rfl

end Discv5.ShellSockaddr.X86_64
