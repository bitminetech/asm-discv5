import ImportedProofs.Secp256k1Sign.RecordSavedSignRISCV64
import ImportedProofs.Secp256k1Sign.RecordPublicRISCV64
import ImportedProofs.Secp256k1Sign.RecordLinkRISCV64

namespace Discv5.RecordBuild.RISCV64
set_option maxRecDepth 42000
set_option maxHeartbeats 3500000
open Discv5.Baseline (Address)

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState NativeEffects PeerLocalPath)
open Discv5.RLPBytes.RISCV64 (textRegion CodeLoaded)
open Discv5.Copy.RISCV64 (Placement)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

variable {layout : TranslatedMemory} {p : Placement} {l : LinkLayout} {s : CPU}
    {entered m : RegisterMachine} {x : Input} {sk : Vector UInt8 32}

open Discv5.RLPUInt.RISCV64.Scheduled (Interleaved)

inductive PayloadRun (layout : TranslatedMemory) (p : Placement) (l : LinkLayout)
    (x : Input) (sk : Vector UInt8 32) (s : CPU) (entered m : RegisterMachine) (plan : Policy layout p) (tick : Nat) :
    CPU → RegisterMachine → List RLPUInt.RISCV64.Access → List RoundEvents → Prop where
  | build {last trace t q r history u v w z}
      (start : Started layout p l x sk s entered m)
      (entry : RLPUInt.RISCV64.Entry (storeLayout p) m (sequenceBase l))
      (run : EncodedSequence (storeLayout p) l x m last trace)
      (projected : VirtualState layout last t)
      (seed : t.mem = (sequenceCPU l s).mem.writeBytes (workPtr s) (prefixBytes x 0))
      (actual : Interleaved layout p.ordinary (storeLayout p) (sequenceBase l) m (during plan tick trace.length) trace q)
      (effects : NativeEffects m r)
      (index : Segment layout p l plan (tick+trace.length) t (slice l 18 1) q r)
      (path : Rounds layout p l s entered (statePtr s) (workPtr s) x sk plan (tick+trace.length+1) (execute begins t) r
        x.entries.length history u v)
      (check : (Segment layout p l plan (tick+trace.length+1+roundTicks history) u (slice l 19 2) v w ∧
        u.pc = linkedAddress l + 0x2a ∧ u.reg 9 = statePtr s ∧ (execute gate u).pc = linkedAddress l + 0x5e))
      (step : Segment layout p l plan (tick+trace.length+1+roundTicks history+2) (execute gate u) (slice l 33 5) w z)
      (ready : Ready layout p l s entered (execute payloadGuard (execute gate u)) z)
      (touched : LocalWrite (workPtr s) false (sequenceCPU l s).mem (execute payloadGuard (execute gate u)).mem)
      (result : Measured l (statePtr s) (workPtr s) x sk s (execute payloadGuard (execute gate u)))
      (saved : Saved s (execute payloadGuard (execute gate u))) :
      PayloadRun layout p l x sk s entered m plan tick (execute payloadGuard (execute gate u)) z trace history

theorem Started.run_payload (a : Started layout p l x sk s entered m)
    (g : SeedGrant layout p l (statePtr s) (workPtr s) m)
    (os : LoopPlatform layout p l (statePtr s) (workPtr s) s entered)
    (seen : ObservedWork layout (workPtr s))
    (space : (frameSP s).toNat + 2224 ≤ 2^64)
    (plan : Policy layout p) (tick : Nat) :
    ∃ out z trace history, PayloadRun layout p l x sk s entered m plan tick out z trace history := by
  obtain ⟨last,trace,t,q,r,history,u,v,w,z,run,projected,seed,actual,eff,index,path,check,step,after,touched,result⟩ :=
    a.payload g os seen space plan tick
  have live := (run.registers a.ready.view projected).trans
    (path.registers.trans ((InPlace.gate u).trans (InPlace.payload_guard _)))
  have entry := (g.entry os seen a.reached rfl space).1
  exact ⟨_,z,trace,history,.build a entry run projected seed actual eff index path check step after touched result
    ((saved_start s l).local_write live touched)⟩

theorem PayloadRun.public {plan tick z layout' entered' m' plan' tick' z' sk' s' u u' xs ys history history'}
    (one : PayloadRun layout p l x sk s entered m plan tick u z xs history)
    (two : PayloadRun layout' p l x sk' s' entered' m' plan' tick' u' z' ys history')
    (ptr : statePtr s = statePtr s') (sp : s.reg 2 = s'.reg 2) :
    xs = ys ∧ history = history' := by
  have work : workPtr s = workPtr s' := by rw [workPtr,workPtr,frameSP,frameSP,sp]
  cases one with
  | build start entry run _ _ _ _ _ rounds _ _ _ _ _ _ =>
    cases two with
    | build start' entry' run' _ _ _ _ _ rounds' _ _ _ _ _ _ =>
      constructor
      · apply sequence_trace entry entry' _ run run'
        apply start.reached.same start'.reached sp
        exact start.seq.trans start'.seq.symm
      · rw [ptr,work] at rounds
        exact rounds.public rounds'

variable {plan : Policy layout p} {tick : Nat} {z : RegisterMachine}
  {u : CPU} {trace : List RLPUInt.RISCV64.Access} {history : List RoundEvents}

theorem PayloadRun.outcome (run : PayloadRun layout p l x sk s entered m plan tick u z trace history) :
    Measured l (statePtr s) (workPtr s) x sk s u ∧ Saved s u ∧
    Ready layout p l s entered u z ∧
    LocalWrite (workPtr s) false (sequenceCPU l s).mem u.mem := by
  cases run with
  | build _ _ _ _ _ _ _ _ _ _ _ ready touched result saved => exact ⟨result,saved,ready,touched⟩

theorem PayloadRun.reject (run : PayloadRun layout p l x sk s entered m plan tick u z trace history) (tooBig : 233 < (payload x).length) :
    ExitPoint l (statePtr s) (workPtr s) x sk s.mem u ∧ Saved s u :=
  ⟨ExitPoint.too_long run.outcome.1 tooBig,run.outcome.2.1⟩

end Discv5.RecordBuild.RISCV64
