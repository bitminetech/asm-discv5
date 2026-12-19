import ImportedProofs.Discv5OnHandshake.RISCV64RecordLinks

namespace Discv5.Hash.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.ENRDecode.RISCV64 (Retired Quiet Covered retired_move)
open Discv5.IDVerify.RISCV64 (hashSetupSteps)

set_option maxHeartbeats 4000000
set_option maxRecDepth 40000

variable {linked : LinkedImage} {layout : TranslatedMemory} {ram : Addr → Prop}
  {s t : CPU} {m mid out : RegisterMachine} {base stop : Addr}
  {peers : List (Option (PeerWrite layout ram))} {es : List Access}
  {p : Discv5.Copy.RISCV64.Placement}

def SetupSchedule.QuietAt (q : SetupSchedule layout ram linked s) :=
  Quiet q.prologue ∧ q.enterCopy = none ∧ Quiet q.copy ∧ Quiet q.args ∧
  q.selector = none ∧ q.enterDigest = none

def setupAccess (linked : LinkedImage) (s : CPU) :=
  entryObservation linked s ++ linkObservation linked .copy ++
    (Discv5.Copy.RISCV64.publicTrace (destination linked .copy) (s.reg 11).toNat
      (wrapperFrame s + 136#64) (s.reg 10)).flatMap nativeCopyObservation ++
    argsObservation linked ++ selectorObservation linked ++ linkObservation linked (digestKind (s.reg 13))

theorem SetupTrace.retired {q : SetupSchedule layout ram linked s}
    (entry : NativeEntry layout ram p linked s m)
    (run : SetupTrace layout ram linked s q m out)
    (idle : q.QuietAt)
    (scope : Covered (· ≠ stop) (setupAccess linked s)) :
    Retired stop m (hashSetupSteps linked s) out := by
  obtain ⟨prologue,copyInput,setup,copyLink,_,native,sys,frame,prefixCode⟩ :=
    prefix_peer_run entry.geometry entry.code entry.executable entry.pc entry.platform entry.view
      q.prologue q.prefixLength q.enterCopy
  obtain ⟨input,projection,owned,permits⟩ := entry.copy.atCall copyInput native sys frame
  obtain ⟨copyReturn,copied,events,copyTrace,_,copiedView,_,resume,_,_,selector,codeAfter,
    perms,_,_,_,afterSys,afterFrame,_⟩ :=
    copy_stage input native projection prefixCode owned permits q.copy q.copyLength
  obtain ⟨quiet1,quiet2,quiet3,quiet4,quiet5,quiet6⟩ := idle
  obtain ⟨prior,g6⟩ := scope.split
  obtain ⟨prior,g5⟩ := prior.split
  obtain ⟨prior,g4⟩ := prior.split
  obtain ⟨prior,g3⟩ := prior.split
  obtain ⟨g1,g2⟩ := prior.split
  cases run with
  | complete prefixRun call _ move same args select jump _ =>
    cases prefixRun.deterministic setup
    cases peer_link_deterministic call copyLink
    cases copy_deterministic move copyTrace
    rw [← same] at g3
    have addr := prefix_call_pc entry q.prefixLength prefixRun
    have addr' := digest_call_pc entry.platform copiedView (sys.trans afterSys) (frame.trans afterFrame)
      perms codeAfter entry.executable resume selector q.argsLength args select
    have a := prefixRun.retired quiet1 g1
    have b := link_retired call quiet2 addr g2
    have c := retired_move input (.refl _) move quiet3 g3
    have d := args.retired quiet4 g4
    have e := select.retired (by simpa only [Quiet,List.mem_singleton,forall_eq] using quiet5) g5
    have f := link_retired jump quiet6 addr' g6
    rw [q.prefixLength] at a
    rw [q.copyLength] at c
    rw [q.argsLength] at d
    exact ((((a.append b).append c).append d).append e).append f

end Discv5.Hash.RISCV64
