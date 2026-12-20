import ImportedProofs.Secp256k1Sign.RecordRunFrameRISCV64

namespace Discv5.RecordBuild.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Baseline (Region)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState)
open Discv5.Copy.RISCV64 (Placement codeRegion)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxRecDepth 42000
set_option maxHeartbeats 3000000

variable {layout : TranslatedMemory} {p : Placement} {l : LinkLayout} {state work : Addr}
    {initial s t : CPU} {entered m u : RegisterMachine} {x : Input} {kind : Envelope}
    {tick : Nat} {plan : Policy layout p}

open Discv5.Reseed.RISCV64 (fetchGranules)

structure OpeningEvents where
  entry : List Access
  index : List Access
  tableCheck : List Access
  guard : List Access

inductive Opening (layout : TranslatedMemory) (p : Placement) (l : LinkLayout)
    (x : Input) (sk : Vector UInt8 32) (s : CPU) (entered m : RegisterMachine)
    (plan : Policy layout p) (tick : Nat) (trace : List RLPUInt.RISCV64.Access) (fields : List RoundEvents) :
    CPU → RegisterMachine → OpeningEvents → Prop where
  | seen {last t q r u v w z}
      (start : Started layout p l x sk s entered m)
      (run : EncodedSequence (storeLayout p) l x m last trace)
      (projected : VirtualState layout last t)
      (index : Segment layout p l plan (tick+trace.length) t (slice l 18 1) q r)
      (path : Rounds layout p l s entered (statePtr s) (workPtr s) x sk plan (tick+trace.length+1)
        (execute begins t) r x.entries.length fields u v)
      (check : Segment layout p l plan (tick+trace.length+1+roundTicks fields) u (slice l 19 2) v w ∧
        u.pc = linkedAddress l + 0x2a ∧ u.reg 9 = statePtr s ∧ (execute gate u).pc = linkedAddress l + 0x5e)
      (step : Segment layout p l plan (tick+trace.length+1+roundTicks fields+2)
        (execute gate u) (slice l 33 5) w z) :
      Opening layout p l x sk s entered m plan tick trace fields (execute payloadGuard (execute gate u)) z
        ⟨wrapperObservations s (entryPrefix l) ++ fetches .sequence l (linkedAddress l),
         wrapperObservations t (slice l 18 1),wrapperObservations u (slice l 19 2),
         wrapperObservations (execute gate u) (slice l 33 5)⟩

theorem PayloadRun.opening {sk trace fields v z}
    (h : PayloadRun layout p l x sk initial entered m plan tick v z trace fields) :
    ∃ e, Opening layout p l x sk initial entered m plan tick trace fields v z e := by
  cases h with
  | build start _ run projected _ _ _ index path check step _ _ _ _ =>
    exact ⟨_,.seen start run projected index path check step⟩

theorem index_view {sk trace last}
    (start : Started layout p l x sk initial entered m)
    (run : EncodedSequence (storeLayout p) l x m last trace)
    (projected : VirtualState layout last t) :
    wrapperObservations t (slice l 18 1) = (fetchGranules (linkedAddress l + 0x28) 2 ++ []) ++ [] := by
  have pc := Option.some.inj (projected.regs.pc.symm.trans run.restored.1)
  rw [RLPUInt.RISCV64.link,start.reached.ret] at pc
  have raw : wrapperObservations t (slice l 18 1) = (fetchGranules t.pc 2 ++ []) ++ [] := by cases l <;> rfl
  rw [raw,pc];rfl

theorem Opening.public {sk sk' i j right m' env k trace fields v z v' z' e e'}
    (one : Opening layout p l x sk i entered m plan tick trace fields v z e)
    (two : Opening layout p l x sk' j right m' env k trace fields v' z' e')
    (left : BeforeAssets layout p l i entered) (rightEntry : BeforeAssets layout p l j right)
    (same : Public i j x sk sk') : e = e' := by
  cases one with
  | seen start run view _ _ check _ =>
    cases two with
    | seen start' run' view' _ _ check' _ =>
      rw [entry_public l (left.pc.trans rightEntry.pc.symm) same.sp same.ptr,
        index_view start run view,index_view start' run' view',gate_events,gate_events,
        check.2.1,check'.2.1,check.2.2.1,check'.2.2.1,same.ptr,payload_events,payload_events,
        check.2.2.2,check'.2.2.2]

end Discv5.RecordBuild.RISCV64
