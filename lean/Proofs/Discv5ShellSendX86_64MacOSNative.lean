import Models.Discv5ShellSendX86_64MacOSNative

namespace Discv5.ShellSend.X86_64.MacOS

open X86 Discv5.Baseline

theorem native_send_causality {api grants table socket s c t}
    (run : SendTransition api grants table socket s (.returns c) (some t)) :
    NativeSend .macos socket .idle table (.outstanding (asRequest s socket)) table ∧
    NativeSend .macos socket (.outstanding (asRequest s socket)) table
      (.completed (asRequest s socket) c) table := by
  cases run with
  | returns completion _ _ _ _ _ own sameFd valid =>
    exact ⟨.issue own sameFd rfl, .complete own valid⟩

theorem native_send_peer {api grants table socket s outcome next}
    (run : SendTransition api grants table socket s outcome next)
    (fd : UInt64) (replacement : Option Nat) (peer : PeerMayReplace socket fd) :
    SendTransition api grants (replace table fd replacement) socket s outcome next := by
  cases run with
  | returns c pc live valid stack tls own sameFd completion =>
    exact .returns c pc live valid stack tls (peer_preserves_ownership own peer) sameFd completion
  | cancelled reason enabled pc live valid own sameFd =>
    exact .cancelled reason enabled pc live valid (peer_preserves_ownership own peer) sameFd

theorem native_send_preserves_slot {api : APIs} {c : Completion} {s : Cpu} :
    let t := api.sendReturn c s
    t.rip = s.mem.readSize .q s.regs.rsp ∧ t.regs.rsp = s.regs.rsp + 8 ∧
    t.regs.rax = replyRegister c ∧ t.ms = s.ms := by
  cases c <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem native_errno_result {api g error s t} (run : ErrnoTransition api g error s t) :
    t.rip = s.mem.readSize .q s.regs.rsp ∧ t.regs.rsp = s.regs.rsp + 8 ∧
    t.regs.rax = api.threadErrno ∧ t.mem = s.mem ∧
    t.mem.readSize .d api.threadErrno = error.toBitVec.zeroExtend 64 := by
  cases run with
  | returns _ _ _ err => exact ⟨rfl, rfl, rfl, rfl, err⟩

theorem native_outcome_unique {api grants table socket s outcome first alternative}
    (a : SendTransition api grants table socket s outcome first)
    (b : SendTransition api grants table socket s outcome alternative) : first = alternative := by
  cases a <;> cases b <;> rfl

end Discv5.ShellSend.X86_64.MacOS
