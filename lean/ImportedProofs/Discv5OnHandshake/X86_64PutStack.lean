import ImportedProofs.Discv5OnHandshake.PutAreas
import ImportedProofs.Discv5OnHandshake.X86_64PutRun

namespace Discv5.OnHandshake.X86_64
open SendMessage (Layout Within)
open OnMessagePacket (local_slice callSP childArea)
open EthLibIdentity.Networking.Discv5 (SessionKeys)
open SessionPut.ExpectedX86_64
open X86
open Crypto.X86_64 (byteView byteView_read64)
open SessionPut.X86_64 (find_input_registers private_stack_spill find_stack_private wholeStack find_input_word)

set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

variable {base : Word} {l : Layout} {d : SendMessage.Input} {q : Pointers}
  {i : Input} {k : SessionKeys} {s t : Cpu}

structure PutStack (l : Layout) (s : Cpu) : Prop where
  lower : 128 ≤ s.regs.rsp.toNat
  upper : s.regs.rsp.toNat + 8 ≤ 2^64
  align : s.regs.rsp.toNat % 16 = 8
  own : ∀ a, (privateStack s).Contains a → l.stack.Contains a
  whole : ∀ a, (wholeStack s).Contains a → l.stack.Contains a
  nested : ∀ a, (SessionFind.X86_64.stack (findInput s)).Contains a → l.stack.Contains a
  spill : ∀ a, ¬l.stack.Contains a → SpillApart s a
  away : ∀ a, ¬l.stack.Contains a → FindUntouched s a

theorem put_stack_bounds (v : l.Valid d) (arch : l.isa = .x86_64) (call : AtChild base l q .put s) :
    PutStack l s := by
  obtain ⟨lower,sub⟩ := local_slice (depth := 128) v (by decide) call.sp
  have ret := link_region v arch
  rw [← call.sp] at ret
  have fit : s.regs.rsp.toNat + 8 ≤ 2^64 := ret.1
  have own (a) (h : (privateStack s).Contains a) := sub.2 a h
  have nested (a) (h : (SessionFind.X86_64.stack (findInput s)).Contains a) :=
    own a (find_stack_private s a h)
  have spill (a) (h : ¬l.stack.Contains a) : SpillApart s a := by
    intro k hk j hj eq
    subst a
    exact h (own _ (private_stack_spill s lower k j hk hj))
  refine ⟨lower,fit,by rw [call.sp]; exact call.aligned,own,?_,nested,spill,
    fun a h => ⟨spill a h,fun bad => h (nested _ bad)⟩⟩
  intro a h
  have start : (s.regs.rsp-128#64).toNat = s.regs.rsp.toNat - 128 := by
    rw [BitVec.toNat_sub_of_le lower]; rfl
  by_cases low : a.toNat < s.regs.rsp.toNat
  · apply own
    change (s.regs.rsp-128#64).toNat ≤ a.toNat ∧ a.toNat < (s.regs.rsp-128#64).toNat + 128
    exact ⟨h.1,by omega⟩
  · apply ret.2
    have hi : a.toNat < (s.regs.rsp-128#64).toNat + 136 := h.2
    change s.regs.rsp.toNat ≤ a.toNat ∧ a.toNat < s.regs.rsp.toNat + 8
    omega

end Discv5.OnHandshake.X86_64
