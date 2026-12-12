import Proofs.Discv5ShellCloseARM64WindowsThunk
import Proofs.Discv5ShellCloseARM64WindowsBranch
import Proofs.Discv5ShellNowARM64SystemPrologue

namespace Discv5.ShellClose.ARM64.Windows

open Arm64 Discv5.Baseline
open Discv5.ShellClose.Windows (Request Completion)
open Discv5.ShellClose.ARM64.MacOS (Writes)
open Discv5.ShellNow.ARM64.System (sitePC site_succ)

private abbrev CloseContext := Discv5.ShellClose.Windows.Context

def callIndex : NativeImport → Fin words.length
  | .socket => ⟨12, by decide⟩
  | .startup => ⟨18, by decide⟩

def callSite (base : Address) (name : NativeImport) : Address :=
  sitePC base (callIndex name).val

def resumeSite (base : Address) (name : NativeImport) : Address :=
  sitePC base ((callIndex name).val + 1)

def atThunk (base : Address) (name : NativeImport) (s : State) : State :=
  (s.writeReg64 .lr (resumeSite base name)).setPC (name.base base)

def issued (name : NativeImport) (u : State) : Request :=
  match name with
  | .socket => .closeSocket (u.readReg64 .x0)
  | .startup => .cleanup

def replyFor (replies : Replies) : NativeImport → ReturnState
  | .socket => replies.close
  | .startup => replies.cleanup

def afterCall (base : Address) (name : NativeImport) (targets : ImportTargets)
    (replies : Replies) (u : State) : State :=
  (replyFor replies name).finish (callTarget base name (name.target targets) (atThunk base name u))

def callTrace (base : Address) (name : NativeImport) (targets : ImportTargets) (u : State) :
    List Observation :=
  [observe u instructions[(callIndex name).val]!] ++ thunkTrace base name ++
    [⟨name.target targets, none, none, some (issued name u)⟩]

theorem callReturnPC (base : Address) (name : NativeImport) (targets : ImportTargets)
    (replies : Replies) (u : State) :
    (afterCall base name targets replies u).pc = resumeSite base name := rfl

theorem callMem (base : Address) (name : NativeImport) (targets : ImportTargets)
    (replies : Replies) (u : State) : (afterCall base name targets replies u).mem = u.mem := rfl

theorem callPreservesContextRegister (base : Address) (name : NativeImport) (targets : ImportTargets)
    (replies : Replies) (u : State) :
    (afterCall base name targets replies u).readReg64 (.gpr 19) = u.readReg64 (.gpr 19) := rfl

theorem executeCall {targets : ImportTargets} {c : CloseContext} {replies : Replies}
    {s u : State} (entry : Entry targets c s) (writes : Writes (allowedWrites s) s.mem u.mem)
    (name : NativeImport) (live : u.status = .Running) (pc : u.pc = callSite s.pc name) :
    CertifiedReplay s targets replies u (callTrace s.pc name targets u)
      [(issued name u, (replyFor replies name).completion)] (afterCall s.pc name targets replies u) := by
  have step : (program s.pc).evalInst instructions[(callIndex name).val]! u = atThunk s.pc name u := by
    cases name
    · change (u.writeReg64 .lr (u.pc + 4#64)).setPC (u.pc + closeBranch) = _
      rw [pc]
      change (u.writeReg64 .lr (sitePC s.pc 12 + 4#64)).setPC (closePC s.pc) = _
      rw [site_succ]
      rfl
    · change (u.writeReg64 .lr (u.pc + 4#64)).setPC (u.pc + cleanupBranch) = _
      rw [pc]
      change (u.writeReg64 .lr (sitePC s.pc 18 + 4#64)).setPC (cleanupPC s.pc) = _
      rw [site_succ]
      rfl
  have body := executeMain (replies := replies) entry writes (callIndex name) pc live step
  have thunk := executeThunk (replies := replies) (u := atThunk s.pc name u) entry writes name live rfl
  have external : CertifiedReplay s targets replies
      (callTarget s.pc name (name.target targets) (atThunk s.pc name u))
      [⟨name.target targets, none, none, some (issued name u)⟩]
      [(issued name u, (replyFor replies name).completion)]
      (afterCall s.pc name targets replies u) := by
    cases name
    · exact .close live rfl (.nil _)
    · exact .cleanup live rfl (.nil _)
  exact (body.append thunk).append external

end Discv5.ShellClose.ARM64.Windows
