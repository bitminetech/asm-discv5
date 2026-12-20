import ImportedProofs.Secp256k1Sign.RecordResumptionARM64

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

structure AtSigner (l : LinkLayout) (base state : Address) (initial : State) (x : Input)
    (sk : Vector UInt8 32) (m : Arm64.Memory) (s : State)
    (c : Nested false .linux (target l base .sign)) (scope : BorrowScope) : Prop where
  issued : Issued l base state (workPtr initial) x sk m s c
  loan : Loan c scope
  held : Held scope state (workPtr initial) (target l base .sign)
  room : SignSpace state (workPtr initial) 2032
  save : ∀ q, savedAt initial q → scope.protected q
  prior : Saved initial s
  pc : s.pc = base + 0xac

variable {initial start s' t' : State} {scope' : BorrowScope}
    {left : BorrowEnvironment scope (fun _ => True)} {right : BorrowEnvironment scope' (fun _ => True)}
    {tick j : Nat} {events : List InstructionObservation}

structure SignRetired (base state : Address) (initial : State) (x : Input)
    (sk : Vector UInt8 32) (m : Arm64.Memory) (t : State) : Prop where
  resume : Resumption base state x sk m initial t (afterSign t)
  rc : (afterSign t).readReg64 .x0 = remap (t.readReg64 .x0)
  stack : t.sp = workPtr initial

theorem AtSigner.retired (h : AtSigner l base state initial x sk m s c scope)
    {actual : State} (run : Scheduled c left tick actual events t) :
    SignRetired base state initial x sk m t := by
  have post := run.2.1
  have back := h.issued.retire post run.2.2.1 h.held h.room h.save h.prior h.pc
  exact ⟨back,(status_branch back.back).2.2.2.2.1,post.stack.trans h.issued.stack⟩

theorem SignRetired.public (a : SignRetired base state initial x sk m t)
    (b : SignRetired base state start x sk' m' t')
    (stack : workPtr initial = workPtr start) (rc : t.readReg64 .x0 = t'.readReg64 .x0) :
    decodedEvents (statusOps (t.readReg64 .x0)) t =
      decodedEvents (statusOps (t'.readReg64 .x0)) t' ∧
    (afterSign t).readReg64 .x0 = (afterSign t').readReg64 .x0 := by
  constructor
  · rw [status_events a.resume.back,status_events b.resume.back,a.resume.back,b.resume.back,
      a.stack,b.stack,stack,rc]
  · rw [a.rc,b.rc,rc]

theorem AtSigner.pair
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
      SignRetired base state initial x sk m t ∧ SignRetired base state start x sk' m' t' ∧
      t.readReg64 .x0 = t'.readReg64 .x0 := by
  have same := a.issued.public (d := d) (s' := s') (m' := m') (sk' := sk') (stack.symm ▸ b.issued)
  obtain ⟨t,t',trace,one,two,_,_,rc⟩ :=
    sign_pair a.issued.prepared b.issued.prepared a.loan b.loan tick j left right
      oneCPU oneCells twoCPU twoCells same release
  exact ⟨t,t',trace,one,two,a.retired one,b.retired two,rc⟩

end Discv5.RecordBuild.ARM64
