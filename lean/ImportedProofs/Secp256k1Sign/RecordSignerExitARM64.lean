import ImportedProofs.Secp256k1Sign.RecordAfterRightsARM64
import ImportedProofs.Secp256k1Sign.RecordReturnPathARM64

namespace Discv5.RecordBuild.ARM64
open Discv5.Baseline (Address)
open Discv5.IDSign.ARM64 (Nested PublicAddresses)
set_option maxRecDepth 44000
set_option maxHeartbeats 3500000

variable {state work base : Address} {l : LinkLayout} {x : Input} {sk sk' : Vector UInt8 32}
    {m m' : Arm64.Memory}

open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Arm64 Crypto.ARM64.Imported
open Discv5.Hash.ARM64 (CallWords CallTrace)
variable {s t : State} {copy sha keccak : Address} {calls : CallWords} {seen : CallTrace}
    {c d : Nested false .linux (target l base .sign)}
open Crypto.Baseline (BorrowScope)
open Crypto.Secp256k1.Sign.ARM64 (Published borrowScope)
open Discv5.IDSign.ARM64 (Preserved)
open Discv5.Imported.Secp256k1Sign.Supplier (remap)

variable {scope : BorrowScope}

open Discv5.IDSign.ARM64 (Loan Scheduled)

variable {initial start s' t' : State} {scope' : BorrowScope}
    {left : BorrowEnvironment scope (fun _ => True)} {right : BorrowEnvironment scope' (fun _ => True)}
    {tick j : Nat} {events : List InstructionObservation}


theorem AtSigner.returned {child : Nested false .linux (target l initial.pc .sign)} {actual : State} (h : AtSigner l initial.pc (statePtr initial) initial
    x sk initial.mem s child scope)
    (run : Scheduled child left tick actual events t) (rights : OutputRights child.cpu t)
    (before : RecordBuild.Stable (workPtr initial) 2032 96 initial.mem child.cpu.mem)
    (grant : SignGrant (statePtr initial) (workPtr initial) (target l initial.pc .sign) initial)
    (assets : AfterAssets l initial.pc (statePtr initial) (workPtr initial) initial.mem)
    (off : ∀ q, savedAt initial q → ¬Copy.ARM64.Within (statePtr initial + 184) 308 q)
    (restore : RestoreGrant initial) :
    ∃ out trace, RecordTail l initial.pc (statePtr initial) (workPtr initial) x sk initial.mem (afterSign t) out trace ∧
      RecordWrite (statePtr initial) (workPtr initial) false (afterSign t).mem out.mem ∧
      ReturnPath initial x sk out := by
  have pos : SignPosition (statePtr initial) (workPtr initial) child.cpu :=
    ⟨h.issued.key,h.issued.hash,h.issued.dst,h.issued.stack⟩
  have resumed := (h.retired run).resume
  have kept := assets.retained pos h.room h.held h.loan grant before run.2.2.1 rights
  have mem : (afterSign t).mem = t.mem := (status_branch resumed.back).2.1
  obtain ⟨out,trace,tailRun,point,saved,write⟩ :=
    resumed.tail (l := l) h.room off (fun _ => mem.symm ▸ kept)
  exact ⟨out,trace,tailRun,write,point.return_path saved restore⟩

theorem AtSigner.readable_pair
    (a : AtSigner l base state initial x sk m s c scope)
    (b : AtSigner l base state start x sk' m' s' d scope')
    (left : BorrowEnvironment scope (fun _ => True)) (right : BorrowEnvironment scope' (fun _ => True))
    (tick j : Nat) {first second : State}
    (oneCPU : CPUProjection c.cpu = CPUProjection first)
    (oneCells : SameCellsOn scope.protected c.cpu.mem first.mem)
    (twoCPU : CPUProjection d.cpu = CPUProjection second)
    (twoCells : SameCellsOn scope'.protected d.cpu.mem second.mem)
    (stack : workPtr initial = workPtr start) (release : (reference x sk).1 = (reference x sk').1) :
    ∃ t t' events, Scheduled c left tick first events t ∧ Scheduled d right j second events t' ∧
      OutputRights c.cpu t ∧ OutputRights d.cpu t' ∧
      SignRetired base state initial x sk m t ∧ SignRetired base state start x sk' m' t' ∧
      t.readReg64 .x0 = t'.readReg64 .x0 := by
  have same := a.issued.public (d := d) (s' := s') (m' := m') (sk' := sk') (stack.symm ▸ b.issued)
  obtain ⟨t,t',trace,one,two,read,read',rc⟩ :=
    sign_pair_readable a.issued.prepared b.issued.prepared a.loan b.loan tick j left right
      oneCPU oneCells twoCPU twoCells same release
  exact ⟨t,t',trace,one,two,read,read',a.retired one,b.retired two,rc⟩

end Discv5.RecordBuild.ARM64
