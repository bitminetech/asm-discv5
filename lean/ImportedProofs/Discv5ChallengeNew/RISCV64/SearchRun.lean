import ImportedProofs.Discv5ChallengeNew.RISCV64.SearchCalls

namespace Discv5.ChallengeNew.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.Baseline (Region)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Bucket.RISCV64 (Placement view savedGpr)
open Discv5.NodeFind.RISCV64
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState PeerWrite Populated present_of_view)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxRecDepth 22000
set_option maxHeartbeats 2000000

variable {layout : TranslatedMemory} {ordinary : Addr → Prop} {p : Placement} {linked : LinkedImage}
  {s current : CPU} {initial m : RegisterMachine}
open Discv5.Reseed.RISCV64 (SamePermission KeepsEager NativeEffects)
open Discv5.LogDistance.RISCV64 (Site)

def searchCode (middle : List instruction) (t : CPU) :=
  setupCode findBlock 6 ++ (middle ++ finishSearchCode t)

def findFrame (s : CPU) : Region := ⟨frame s - 112#64, 112⟩

/-- The actual callee trace is cut out of the same peer schedule as the caller.
The optional sequence read and the store arguments follow from its return value. -/
structure SearchRun (plan : Timeline layout ordinary) (start : Nat) (p : Placement)
    (linked : LinkedImage) (s : CPU) (initial m : RegisterMachine) (current : CPU)
    (child last out : RegisterMachine) (middle : List instruction) (t : CPU) : Prop where
  setup : ExecutionAt plan (s.reg 1) start m (setupCode findBlock 6) child
  admitted : FindContext layout ordinary p child (lookupBase linked)
  inputs : CallerState layout ordinary linked s initial child (beforeSearch linked current)
  args : FindArgs linked s (beforeSearch linked current)
  actual : LookupRun layout ordinary (lookupBase linked) child
    (ticks plan (start + (setupCode findBlock 6).length) middle.length) middle
    (fullTrace p child (lookupBase linked)) last
  result : LookupReturned layout ordinary p linked s initial child (beforeSearch linked current) last t
    (ticks plan (start + (setupCode findBlock 6).length) middle.length)
  finish : ExecutionAt plan (s.reg 1) (start + (setupCode findBlock 6).length + middle.length)
    last (finishSearchCode t) out
  execution : ExecutionAt plan (s.reg 1) start m (searchCode middle t) out
  state : CallerState layout ordinary linked s initial out (beforeStore linked t)
  store : SequenceArgs linked s (beforeStore linked t) (s.reg 11 + 127#64)
  kept : ∀ a, ¬ (findFrame s).Contains a → (beforeStore linked t).mem.read8 a = current.mem.read8 a
  effects : NativeEffects m out
  bound : (searchCode middle t).length ≤ 133530

theorem search_bound (middle : List instruction) (t : CPU) (bound : middle.length ≤ 133521) :
    (searchCode middle t).length ≤ 133530 := by
  have sizes : (setupCode findBlock 6).length = 3 ∧ (setupCode sequenceBlock 7).length = 4 :=
    ⟨rfl, rfl⟩
  have opt : (lookupCode t).length ≤ 2 := by unfold lookupCode; split <;> decide
  simp only [searchCode, finishSearchCode, List.length_append, sizes.1, sizes.2]
  omega

theorem search_run (entry : Entry layout ordinary p linked s initial)
    (platform : FindPlatform linked s p initial ordinary) (images : FindImages linked s)
    (align : (cpuRoot s).toNat % 8 = 0)
    (before : CallerState layout ordinary linked s initial m current)
    (args : SearchInputs linked s current) (plan : Timeline layout ordinary) (start : Nat) :
    ∃ child last out middle t, SearchRun plan start p linked s initial m current child last out middle t := by
  obtain ⟨child, setup, state, actual, nonce, unchanged, setupEffects⟩ := start_search entry before args plan start
  obtain ⟨context, stackAt, _⟩ := find_admission entry platform images state.native state.resources
    state.system state.physical actual
  let atFind := start + (setupCode findBlock 6).length
  obtain ⟨last, t, middle, path, native, limit, result⟩ := find_stage entry platform images
    state.native state.resources state.system state.physical actual _ (ticks_length plan atFind _)
  have count := native.lengths.trans (ticks_length plan atFind _)
  rw [← count] at native path result limit
  have located := (preserved_nonce state.native result.native result.saved).trans nonce
  obtain ⟨out, finish, post, store, unchanged', finishEffects⟩ := end_search entry align
    ⟨result.native, result.resources, result.system, result.ram⟩ result.pc result.result result.sp located
    plan (atFind + middle.length)
  have mid : ExecutionAt plan (s.reg 1) atFind child middle last := by
    refine ⟨native, ?_⟩
    obtain ⟨serial, eq, _, writes, _⟩ := result.serial
    rw [eq]
    exact history_footprint writes _
  refine ⟨_, _, _, _, _, setup, context, state, actual, path, result, finish,
    setup.append (mid.append finish), post, store, ?_, (setupEffects.trans result.effects).trans finishEffects, search_bound _ _ ?_⟩
  · intro a outside
    rw [unchanged', result.kept a, unchanged]
    unfold stack
    rw [stackAt]
    exact outside
  · rwa [ticks_length] at limit

end Discv5.ChallengeNew.RISCV64
