import ImportedProofs.Secp256k1Sign.RecordConfidentialX86_64

namespace Discv5.RecordBuild.X86_64
open X86
open Crypto.Baseline (Authority BorrowScope)
open Discv5.Baseline (Address Region)
open Crypto.X86_64 (byteView read64_write64)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid)
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
open Crypto.HMACSHA256 (regionSlice_inside)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.X86_64 (Environment Event)
open Discv5.IDSign.X86_64 (Nested Preserved Scheduled)
open Discv5.IDVerify.X86_64.CallerABI (returnPC)
open Discv5.Copy.X86_64 (Observation)
open Discv5.Hash.X86_64 (allEvents)
open Discv5.IDSign.X86_64 (TextBounds)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
attribute [local irreducible] reference signature wire


open Crypto.X86_64 (platformState)
open Crypto.X86_64.SHA (stablePlatform)
open Crypto.Poly1305.X86_64 (scalarShape)

variable {s t u : Cpu} {l : LinkLayout} {base state work : Val} {x : Input} {sk : Vector UInt8 32}

theorem local_platform (ops : List Instr) (s : Cpu)
    (checked : ops.all (fun i => (scalarShape i.op).isSome) = true) :
    stablePlatform (execute ops s) = stablePlatform s := by
  induction ops generalizing s with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.all_cons,Bool.and_eq_true] at checked
    refine (ih (step i s) checked.2).trans ?_
    suffices p : platformState (step i s) = platformState s from
      congrArg (fun z => (z.1,z.2.1,z.2.2.2)) p
    obtain ⟨⟨form,eq⟩,_⟩ := Option.isSome_iff_exists.mp checked.1
    exact Crypto.X86_64.scalar_platform_frame i s ⟨form,eq⟩

theorem locate_platform (s : Cpu) : stablePlatform (execute locate s) = stablePlatform s := by
  simp only [locate,execute,List.foldl_cons,List.foldl_nil]
  cases live : s.ms with
  | none =>
    rw [step_imulr .q .rcx (.reg .r12) (some 96) live (by decide) rfl,
      step_lea .q .r13 _ (by exact live) rfl]
    rfl
  | some err =>
    rw [X86.step_stopped _ _ (by simp [Cpu.stopped,live]),X86.step_stopped _ _ (by simp [Cpu.stopped,live])]

theorem branch_platform (l : LinkLayout) (e : Edge) (s : Cpu) :
    stablePlatform (step (branch e l) s) = stablePlatform s := by
  cases live : s.ms with
  | some err => rw [X86.step_stopped _ _ (by simp [Cpu.stopped,live])]
  | none =>
    simp [branch,X86.step,Cpu.stopped,live,stablePlatform,Cpu.halt]
    split <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem Transfer.platform {g bs events} (h : Transfer g s t bs events) :
    stablePlatform t = stablePlatform s := by
  have eq := congrArg stablePlatform h.frame
  exact eq

theorem FieldRun.platform {auth i e part events} (h : FieldRun auth l base state work x sk i e part s u t events) :
    stablePlatform t = stablePlatform s := by
  have eq := congrArg stablePlatform h.done.restored.2.2.2.symm
  change stablePlatform t = stablePlatform u at eq
  rw [eq,← h.code,execute,List.foldl_append]
  exact (branch_platform l part.edge _).trans
    (local_platform (args part) s (by cases part <;> decide +kernel))

theorem Rounds.platform {auth j history} (h : Rounds auth l base state work x sk s j history t) :
    stablePlatform t = stablePlatform s := by
  induction h with
  | zero => rfl
  | succ _ _ one ih =>
    cases one with
    | pair _ _ first second =>
      rw [local_platform advance _ (by decide +kernel),second.platform,first.platform,
        locate_platform,local_platform gate _ (by decide +kernel),ih]

theorem PayloadRun.platform {a auth trace history} (h : PayloadRun a auth l x sk s t trace history) :
    stablePlatform t = stablePlatform s := by
  cases h with
  | @build v _ _ w _ _ run path _ _ _ _ =>
    have eq := congrArg stablePlatform run.restored.2.2.2.symm
    change stablePlatform v = stablePlatform (execute entry s) at eq
    have init : stablePlatform (step initIndex v) = stablePlatform v :=
      local_platform [initIndex] v (by decide +kernel)
    rw [local_platform payloadGuard _ (by decide +kernel),local_platform gate _ (by decide +kernel),
      path.platform,init,eq,local_platform entry _ (by decide +kernel)]

end Discv5.RecordBuild.X86_64
