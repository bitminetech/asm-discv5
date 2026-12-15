import Proofs.Discv5ShellReceiveMacOSX86Measured

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

namespace Clock

variable {s v : Cpu} {api stop a : Val} {c : ClockReply}
    {tr : Trace} {exports : String → Val} {rights : Rights}

theorem split_at (h : Run api stop c s tr v) (n : Nat) :
    ∃ mid, Run api stop c s (tr.take n) mid ∧ Run api stop c mid (tr.drop n) v := by
  induction h generalizing n with
  | done =>
    rw [List.take_nil,List.drop_nil]
    exact ⟨_,.done _,.done _⟩
  | instruction i live away ordinary fetched retire tail ih =>
    cases n with
    | zero => exact ⟨_,.done _,.instruction i live away ordinary fetched retire tail⟩
    | succ n =>
      obtain ⟨v,front,rest⟩ := ih n
      exact ⟨v,.instruction i live away ordinary fetched retire front,rest⟩
  | clock live site away args tail ih =>
    cases n with
    | zero => exact ⟨_,.done _,.clock live site away args tail⟩
    | succ n =>
      obtain ⟨v,front,rest⟩ := ih n
      exact ⟨v,.clock live site away args front,rest⟩

abbrev Elsewhere := Discv5.ShellNow.X86_64.MacOS.Peer
abbrev Portion (s : Cpu) (api : Val) (c : ClockReply) := Run api (LocalCall.link s.rip .now) c
abbrev Complete (s : Cpu) (api : Val) (c : ClockReply) := Returned api (LocalCall.link s.rip .now) c

theorem shift (e : EntryLoans s exports) (map : Mapping s api rights)
    (safe : Elsewhere (clockChild s) a) (h : Portion s api c (clockChild s) tr v) (b : BitVec 8) :
    Portion s api c (patch (clockChild s) a b) tr (patch v a b) := by
  have pc : (prologue s).rip = pcAt s.rip LocalCall.now.slot := rfl
  obtain ⟨_,_,link,_⟩ := local_call .now s.rip (prologue s) pc e.live e.target
  change Discv5.ShellNow.X86_64.MacOS.continuation (clockChild s) = LocalCall.link s.rip .now at link
  unfold Portion at h ⊢
  rw [← link] at h ⊢
  exact prefix_patch (clock_entry e map) a b safe h

theorem shift_full (e : EntryLoans s exports) (map : Mapping s api rights)
    (safe : Elsewhere (clockChild s) a) (h : Complete s api c (clockChild s) tr v) (b : BitVec 8) :
    Complete s api c (patch (clockChild s) a b) tr (patch v a b) :=
  ⟨shift e map safe h.1 b,h.2⟩

end Clock

end Discv5.ShellReceive.MacOS.X86_64
