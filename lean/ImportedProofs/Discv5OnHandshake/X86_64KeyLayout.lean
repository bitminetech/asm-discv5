import ImportedProofs.Discv5OnHandshake.X86_64Call
import ImportedProofs.Discv5OnHandshake.Loan
import Proofs.Discv5DeriveKeysX86_64Frame

namespace Discv5.OnHandshake.X86_64

open SendMessage (Layout Within)
open OnMessagePacket (challengeSlot callSP childArea local_slice)
open DeriveKeys.X86_64 (buffers frameSP)

variable {base : Word} {l : Layout} {d : SendMessage.Input} {q : Pointers}
  {j : Nat} {t : X86.Cpu}

theorem key_arguments (call : AtChild base l q .derive t)
    (work : q.work = l.scratch.base) (state : q.state = l.state)
    (slot : q.slot = (challengeSlot l j).base) :
    buffers t = keyBuffers l j := by
  have args := call.args.2
  change [some (t.regs.rdi), some (t.regs.rsi), some (t.regs.rdx), some (t.regs.rcx), some (t.regs.r8)] =
    [some (q.state), some (q.work + 296), some (q.slot + 72), some (q.work + 11024), some (q.work + 13064)] at args
  simp only [List.cons.injEq,Option.some.injEq,and_true] at args
  obtain ⟨scalar,peer,salt,ids,output⟩ := args
  change DeriveKeys.Buffers.mk (t.regs.rdi) (t.regs.rsi) (t.regs.rdx) (t.regs.rcx) (t.regs.r8) = _
  rw [scalar,peer,salt,ids,output,work,state,slot]
  rfl

theorem key_layout (v : l.Valid d) (bound : j < 32)
    (call : AtChild base l q .derive t)
    (work : q.work = l.scratch.base) (state : q.state = l.state)
    (slot : q.slot = (challengeSlot l j).base) :
    DeriveKeys.X86_64.Layout t := by
  have ptr : t.regs.get .rsp = callSP l := call.sp
  obtain ⟨room,inside⟩ := local_slice (sp := t.regs.get .rsp) (depth := 2080) v (by decide) ptr
  have aligned := call.aligned
  rw [← ptr] at aligned
  have top : (t.regs.get .rsp).toNat + 8 ≤ 2^64 := by
    rw [ptr,callSP,OnMessagePacket.lower_stack v (OnMessagePacket.save_depth l)]
    have main := v.stackTop
    have n := v.stackRoom
    have h := OnMessagePacket.save_depth l
    have own := show 56 ≤ OnMessagePacket.saveDepth l by cases hp : l.isa <;>
      simp [OnMessagePacket.saveDepth,hp]
    omega
  refine ⟨room,aligned,top,?_⟩
  rw [key_arguments call work state slot]
  apply (key_loan v bound).valid v
  have eq : frameSP t - 1272#64 = t.regs.get .rsp - 2080#64 := by
    change t.regs.get .rsp - 808#64 - 1272#64 = _
    rw [BitVec.sub_sub]
    rfl
  unfold DeriveKeys.X86_64.stack
  rw [eq]
  have low := v.stackRoom
  have fit := (t.regs.get .rsp).isLt
  have start : (t.regs.get .rsp - 2080#64).toNat = (t.regs.get .rsp).toNat - 2080 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact room)]
    rfl
  have upper := v.stackTop
  have endPos : (t.regs.get .rsp).toNat = l.sp.toNat -
      (OnMessagePacket.saveDepth l + l.linkBytes) := ptr ▸
    OnMessagePacket.lower_stack v (OnMessagePacket.save_depth l)
  have saved : 56 ≤ OnMessagePacket.saveDepth l := by
    cases hp : l.isa <;> simp [OnMessagePacket.saveDepth,hp]
  have stackLow : l.stack.base.toNat = l.sp.toNat - l.depth :=
    OnMessagePacket.lower_stack v (Nat.le_refl _)
  have bytes : l.stack.bytes = l.depth + l.linkBytes := rfl
  have first := inside.1
  have whereLow : l.stack.base.toNat ≤ (t.regs.get .rsp - 2080#64).toNat :=
    (inside.2 _ (show (childArea (t.regs.get .rsp) 2080).Contains
      (t.regs.get .rsp - 2080#64) from ⟨le_rfl,Nat.lt_add_of_pos_right (by change 0 < 2080; decide)⟩)).1
  constructor
  · change (t.regs.get .rsp - 2080#64).toNat + 2088 ≤ 2^64
    omega
  · intro a ha
    change (t.regs.get .rsp - 2080#64).toNat ≤ a.toNat ∧
      a.toNat < (t.regs.get .rsp - 2080#64).toNat + 2088 at ha
    unfold Crypto.Baseline.Region.Contains
    omega

end Discv5.OnHandshake.X86_64
