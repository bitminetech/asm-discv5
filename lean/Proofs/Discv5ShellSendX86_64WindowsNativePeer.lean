import Proofs.Discv5ShellSendX86_64WindowsPatch

namespace Discv5.ShellSend.X86_64.Windows

open X86
open Discv5.ShellSend.X86_64.Linux (actionRegion readBytes patch patchMemory patch_readN patch_readBytes)

theorem patch_arguments {api g initial act a byte s}
    (peer : Peer api g initial act a)
    (slots : BytesGranted (frame initial.regs.rsp).Contains g.readable (s.regs.rsp + 40) 12) :
    arguments (patch s a byte) = arguments s := by
  have away (i : Nat) (hi : i < 12) : a ≠ s.regs.rsp + 40 + BitVec.ofNat 64 i :=
    fun eq => peer.2.2.2.1 (.inl (eq ▸ (slots i hi).1))
  have addr : (patchMemory s.mem a byte).readSize .q (s.regs.rsp + 40) =
      s.mem.readSize .q (s.regs.rsp + 40) :=
    patch_readN _ _ _ _ 8 (fun i hi => away i (by omega))
  have size : (patchMemory s.mem a byte).readSize .d (s.regs.rsp + 48) =
      s.mem.readSize .d (s.regs.rsp + 48) := by
    apply patch_readN
    intro i hi
    have h := away (8+i) (by change i < 4 at hi; omega)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_assoc s.regs.rsp 40] at h
    exact h
  simp only [arguments, patch, addr, size]

theorem patch_request {api g table socket initial act a byte s}
    (peer : Peer api g initial act a)
    (grant : Granted api g table socket initial act (.send s.rip (arguments s) s.regs.rsp (api.sendVolatile.homeWrites.map fun w => w.1.val))) :
    asRequest (patch s a byte) socket = asRequest s socket := by
  obtain ⟨_, _, _, _, _, _, payload, destination, _, slots⟩ := grant
  have outPayload i (fit : i < (arguments s).size.toNat) :
      a ≠ (arguments s).payload + BitVec.ofNat 64 i := by
    intro eq
    exact peer.2.2.1 ⟨actionRegion initial act, by simp [inputRegions], eq ▸ (payload i fit).1⟩
  have outDestination i (fit : i < (arguments s).destinationSize.toNat) :
      a ≠ (arguments s).destination + BitVec.ofNat 64 i := by
    intro eq
    exact peer.2.2.2.1 (.inl (eq ▸ (destination i fit).1))
  have argsEq := patch_arguments (byte := byte) peer (s := s) slots
  unfold asRequest
  simp only [argsEq]
  simp only [patch,
    show readBytes (patchMemory s.mem a byte) (arguments s).payload (arguments s).size.toNat =
      readBytes s.mem (arguments s).payload (arguments s).size.toNat from patch_readBytes _ _ _ _ _ outPayload,
    show readBytes (patchMemory s.mem a byte) (arguments s).destination (arguments s).destinationSize.toNat =
      readBytes s.mem (arguments s).destination (arguments s).destinationSize.toNat from patch_readBytes _ _ _ _ _ outDestination]

private theorem patch_native {api g initial act a byte s home}
    (peer : Peer api g initial act a) (stack : NativeStack g initial s.regs.rsp home)
    (c : Volatile) (value : BitVec 32) :
    nativeReturn c value (patch s a byte) = patch (nativeReturn c value s) a byte := by
  have ret := patch_stack (s := s) (byte := byte) peer stack.1
  have writes := writeHome_peer (m := s.mem) (byte := byte) (rsp := s.regs.rsp) (address := a)
    c (fun i hi eq => peer.2.2.2.1 (.inl (eq ▸ (stack.2.2.1 i hi).1)))
  simp only [patch] at ret
  simp only [nativeReturn, patch, Discv5.ShellNow.X86_64.Windows.Completion.finish, writes, ret]

private theorem patch_frame {api g initial act a byte s}
    (peer : Peer api g initial act a) (stack : ReturnStack g initial s.regs.rsp)
    (permitted : NativeFrame g s) : NativeFrame g (patch s a byte) := by
  have ret := patch_stack (s := s) (byte := byte) peer stack
  refine ⟨permitted.1, permitted.2.1, permitted.2.2.1, permitted.2.2.2.1, ?_, ?_⟩
  · change g.executable ((patch s a byte).mem.readSize .q s.regs.rsp)
    rw [ret]
    exact permitted.2.2.2.2.1
  · change canonical ((patch s a byte).mem.readSize .q s.regs.rsp) = true
    rw [ret]
    exact permitted.2.2.2.2.2

theorem Commute.send {api g table socket initial act a byte s c t}
    (peer : Peer api g initial act a)
    (grant : Granted api g table socket initial act (.send s.rip (arguments s) s.regs.rsp
      (api.sendVolatile.homeWrites.map fun w => w.1.val)))
    (run : SendTransition api g table socket s c t) :
    SendTransition api g table socket (patch s a byte) c (patch t a byte) := by
  have request := patch_request (byte := byte) peer grant
  obtain ⟨_, _, _, _, _, _, _, _, stack, slots⟩ := grant
  obtain ⟨live, pc, permitted, issue, complete, result⟩ := run
  refine ⟨live, pc, ?_, ?_, ?_, ?_⟩
  · unfold SendPermitted
    rw [patch_arguments (s := s) peer slots]
    exact ⟨patch_frame peer stack.1 permitted.1, permitted.2⟩
  · rw [request]
    exact issue
  · rw [request]
    exact complete
  · rw [result]
    exact (patch_native (s := s) peer stack api.sendVolatile (replyRegister c)).symm

theorem Commute.error {api g table socket initial act a byte s code t}
    (peer : Peer api g initial act a)
    (grant : Granted api g table socket initial act (.error s.rip s.regs.rsp
      (api.errorVolatile.homeWrites.map fun w => w.1.val)))
    (run : ErrorTransition api g code s t) :
    ErrorTransition api g code (patch s a byte) (patch t a byte) := by
  obtain ⟨_, _, _, stack⟩ := grant
  obtain ⟨live, pc, allowed, result⟩ := run
  refine ⟨live, pc, patch_frame peer stack.1 allowed, ?_⟩
  rw [result]
  exact (patch_native (s := s) peer stack api.errorVolatile code.toBitVec).symm

end Discv5.ShellSend.X86_64.Windows
