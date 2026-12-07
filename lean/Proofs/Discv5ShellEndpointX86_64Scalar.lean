import Proofs.Discv5ShellEndpointX86_64Fetch
import Proofs.Discv5IPLANX86_64Steps

namespace Discv5.ShellEndpoint.X86_64

open X86 Discv5.Baseline
open Discv5.Action.X86_64 (Access)
open Discv5.Zero.X86_64 (Grants)
open Discv5.Bucket.X86_64 (offset_in)
open Discv5.ShellSockaddr.X86_64 (memory zeroRax setLength branch sitePC site_add putReg putMem readN_from)

def At (profile : Profile) (off : Nat) (i : Instr) : Prop :=
  off < (image profile).length ∧ off ∈ (offsets profile) ∧ decode ((image profile).drop off) = some i

instance (profile : Profile) (off : Nat) (i : Instr) : Decidable (At profile off i) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def plain (s : Cpu) (off width : Nat) : Access := ⟨sitePC s.rip off, width, none, none⟩
def reading (s : Cpu) (off width loc size : Nat) : Access :=
  ⟨sitePC s.rip off, width, some (input s + BitVec.ofNat 64 loc, size), none⟩
def writing (s : Cpu) (off width loc size : Nat) : Access :=
  ⟨sitePC s.rip off, width, none, some (output s + BitVec.ofNat 64 loc, size)⟩
def returning (s : Cpu) (off : Nat) : Access := ⟨sitePC s.rip off, 1, some (s.regs.rsp, 8), none⟩


theorem at_step {profile : Profile} {g : Grants} {s t u : Cpu} {off : Nat} {i : Instr} {event : Access}
    (entry : Entry profile g s) (cur : Cursor profile s off t) (hit : At profile off i)
    (semantics : step i t = u) (seen : observe t i = event) :
    Segment profile s.rip (continuation s) t [event] u := by
  rw [← seen]
  exact retire entry cur hit.1 hit.2.1 hit.2.2 semantics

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

end Discv5.ShellEndpoint.X86_64
