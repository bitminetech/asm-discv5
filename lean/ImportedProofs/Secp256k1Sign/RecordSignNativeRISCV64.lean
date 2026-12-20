import ImportedProofs.Secp256k1Sign.RecordSignRetireRISCV64

namespace Discv5.RecordBuild.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256.RISCV64 (EntrySailText)
open Crypto.HMACSHA256 (regionSlice_inside)
open Crypto.Secp256k1.Sign.RISCV64 (borrowScope linkedText destination instructionBudget)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState NativeEffects SamePermission PeerLocalPath)
open Discv5.Copy.RISCV64 (Placement)
open Discv5.IDSign.RISCV64 (Nested Loan Preserved)
open Discv5.IDSign.RISCV64.Linux (Context Live LinuxText Trace)
set_option maxRecDepth 46000
set_option maxHeartbeats 3600000

variable {layout : TranslatedMemory} {p : Placement} {l : LinkLayout} {state work : Addr}
  {initial s t : CPU} {entered m u : RegisterMachine} {x : Input} {sk : Vector UInt8 32}
  {plan : Policy layout p} {tick : Nat} {before : Arm64.Memory}
  {scope : BorrowScope} {c : Nested (linkedAddress l + relative l .sign)}
  {schedule : MemorySchedule scope.protected}


structure AtSigner (layout : TranslatedMemory) (p : Placement) (l : LinkLayout)
    (state : Addr) (initial : CPU) (entered : RegisterMachine) (x : Input) (sk : Vector UInt8 32)
    (before : Arm64.Memory) (s : CPU) (m : RegisterMachine)
    (c : Nested (linkedAddress l + relative l .sign)) {scope : BorrowScope}
    (schedule : MemorySchedule scope.protected) : Prop where
  issued : Issued l state (workPtr initial) x sk before s c
  ready : Ready layout p l initial entered c.cpu m
  boundary : SignBoundary layout p l state initial entered schedule
  live : Live (linkedAddress l + relative l .sign) c.cpu
  loan : Loan c scope
  prior : Saved initial s

variable {other : TranslatedMemory} {q : Placement} {scope' : BorrowScope}
    {start s' t' : CPU} {entered' m' u' : RegisterMachine} {sk' : Vector UInt8 32}
    {before' : Arm64.Memory} {d : Nested (linkedAddress l + relative l .sign)}
    {right : MemorySchedule scope'.protected} {j : Nat} {events : List (List Access)}
    {env : Policy other q}

theorem SignRetired.public
    (a : SignRetired layout p l state initial entered x sk before plan tick m u c schedule events t)
    (b : SignRetired other q l state start entered' x sk' before' env j m' u' d right events t')
    (rc : t.reg 10 = t'.reg 10) :
    statusSites l (t.reg 10) = statusSites l (t'.reg 10) ∧
    wrapperObservations t (statusSites l (t.reg 10)) =
      wrapperObservations t' (statusSites l (t'.reg 10)) ∧
    (afterSign t).reg 10 = (afterSign t').reg 10 := by
  refine ⟨congrArg _ rc,?_,?_⟩
  · rw [status_events,status_events,a.resume.back,b.resume.back,rc]
  · exact (status_branch a.resume.back).2.2.2.2.2.trans ((congrArg _ rc).trans
      (status_branch b.resume.back).2.2.2.2.2.symm)

theorem AtSigner.pair
    (a : AtSigner layout p l state initial entered x sk before s m c schedule)
    (b : AtSigner other q l state start entered' x sk' before' s' m' d right)
    (plan : Policy layout p) (env : Policy other q) (tick j : Nat)
    (stack : workPtr initial = workPtr start) (release : (reference x sk).1 = (reference x sk').1) :
    ∃ u u' t t' events,
      SignRetired layout p l state initial entered x sk before plan tick m u c schedule events t ∧
      SignRetired other q l state start entered' x sk' before' env j m' u' d right events t' ∧
      t.reg 10 = t'.reg 10 := by
  have same := a.issued.public (d := d) (s' := s') (m' := before') (sk' := sk') (stack.symm ▸ b.issued)
  obtain ⟨t,t',trace,leftRun,rightRun,_,_,rc⟩ :=
    sign_pair a.issued.prepared b.issued.prepared a.loan b.loan tick j schedule right same release
  obtain ⟨u,first⟩ := a.issued.retired a.ready a.boundary a.live a.loan a.prior plan leftRun
  obtain ⟨u',second⟩ := b.issued.retired b.ready b.boundary b.live b.loan b.prior env rightRun
  exact ⟨u,u',t,t',trace,first,second,rc⟩

end Discv5.RecordBuild.RISCV64
