import ImportedProofs.Secp256k1Sign.RecordSignMachineRISCV64
import ImportedProofs.Secp256k1Sign.RecordResumptionRISCV64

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


open Discv5.IDSign.RISCV64 (Scheduled)

structure SignBoundary (layout : TranslatedMemory) (p : Placement) (l : LinkLayout)
    (state : Addr) (initial : CPU) (entered : RegisterMachine)
    {scope : BorrowScope} (schedule : MemorySchedule scope.protected) : Prop where
  os : LoopPlatform layout p l state (workPtr initial) initial entered
  room : SignSpace state (workPtr initial) 2224
  apart : TextApart l (workPtr initial)
  held : Held scope state (workPtr initial) (linkedAddress l + relative l .sign)
  saved : ∀ q, savedAt initial q → scope.protected q
  caller : ∀ q, remainingText l q → scope.protected q
  seen : ∀ q, layout.observed q → scope.protected q
  placement : LinuxText (linkedAddress l + relative l .sign) initial
  rights : ∀ n q, SamePermission q (q.write (schedule.advance n q))

structure SignRetired (layout : TranslatedMemory) (p : Placement) (l : LinkLayout)
    (state : Addr) (initial : CPU) (entered : RegisterMachine) (x : Input) (sk : Vector UInt8 32)
    (before : Arm64.Memory) (plan : Policy layout p) (tick : Nat) (m u : RegisterMachine)
    (c : Nested (linkedAddress l + relative l .sign)) {scope : BorrowScope}
    (schedule : MemorySchedule scope.protected) (events : List (List Access)) (t : CPU) : Prop where
  run : Scheduled c schedule tick events t
  native : ∃ last asts, Trace (linkedAddress l + relative l .sign) layout p.ordinary m
      (during plan tick events.length) events asts last ∧
    PeerLocalPath layout p.ordinary m (during plan tick events.length) asts last ∧
    asts.length = events.length ∧ asts.length ≤ instructionBudget (linkedAddress l + relative l .sign) ∧
    Ready layout p l initial entered t last ∧
    Segment layout p l plan (tick+events.length) t (statusSites l (t.reg 10)) last u
  effects : NativeEffects m u
  ready : Ready layout p l initial entered (afterSign t) u
  resume : Resumption l state x sk before initial t (afterSign t)

theorem Issued.retired (h : Issued l state (workPtr initial) x sk before s c)
    (start : Ready layout p l initial entered c.cpu m)
    (boundary : SignBoundary layout p l state initial entered schedule)
    (live : Live (linkedAddress l + relative l .sign) c.cpu)
    (loan : Loan c scope) (prior : Saved initial s)
    (plan : Policy layout p) {events} (run : Scheduled c schedule tick events t) :
    ∃ u, SignRetired layout p l state initial entered x sk before plan tick m u c schedule events t := by
  let ctx : Context c schedule layout p.ordinary m :=
    ⟨entered,initial,loan,boundary.placement,live,boundary.rights,boundary.seen,
      boundary.os.wrapper,start.view,start.sys,start.perms,start.ram⟩
  obtain ⟨last,asts,trace,path,len,bound,view,system,ram,perm⟩ :=
    ctx.retired run _ (during_length (p := p) plan tick _)
  have ready := h.ready start boundary.os boundary.room boundary.apart boundary.caller
    run.2.2.1 view system ram perm
  have resume := h.retire run.2.1 run.2.2.1 boundary.held boundary.room boundary.saved prior ready.caller
  obtain ⟨u,branch,after,effects⟩ := ready.linear boundary.os resume.path
    (status_branch resume.back).2.1 _ (window_length plan (tick+events.length) _)
  exact ⟨u,run,⟨last,asts,trace,path,len,bound,ready,branch⟩,trace.effects.trans effects,after,resume⟩

end Discv5.RecordBuild.RISCV64
