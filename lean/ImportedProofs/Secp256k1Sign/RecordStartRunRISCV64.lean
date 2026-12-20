import ImportedProofs.Secp256k1Sign.RecordMeasureRISCV64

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

def statePtr (s : CPU) := s.reg 10
def workPtr (s : CPU) := frameSP s + 112

variable {layout : TranslatedMemory} {p : Placement} {l : LinkLayout} {s : CPU}
    {entered m : RegisterMachine} {x : Input} {sk : Vector UInt8 32}

structure Started (layout : TranslatedMemory) (p : Placement) (l : LinkLayout) (x : Input)
    (sk : Vector UInt8 32) (s : CPU) (entered m : RegisterMachine) : Prop where
  reached : AtSequence l s m
  ready : Ready layout p l s entered (sequenceCPU l s) m
  kept : StateKept s.mem (sequenceCPU l s).mem (statePtr s)
  table : StateInput (sequenceCPU l s).mem (statePtr s) x sk
  ptr : (sequenceCPU l s).reg 9 = statePtr s
  stack : (sequenceCPU l s).reg 2 = workPtr s - 112
  seq : s.mem.read64 (s.reg 10 + 104) = x.seq.toBitVec

private theorem sequence_regs (l : LinkLayout) (s : CPU) :
    (sequenceCPU l s).reg 2 = frameSP s ∧ (sequenceCPU l s).reg 9 = statePtr s ∧
      (sequenceCPU l s).mem = (openedState s).mem := by
  have key (a : CPU) :
      let b := entryState .sequence l (linkedAddress l) a
      b.reg 2 = a.reg 2 ∧ b.reg 9 = a.reg 9 ∧ b.mem = a.mem := by
    simp (config := {decide := true}) [entryState,CPU.reg,CPU.put]
  obtain ⟨sp,ptr,mem⟩ := key (openedState s)
  exact ⟨sp.trans (entry_effect s).stack,ptr.trans (entry_effect s).state,mem⟩

theorem start_record (os : LoopPlatform layout p l (statePtr s) (workPtr s) s entered)
    (data : StateInput s.mem (statePtr s) x sk)
    (start : Ready layout p l s entered s entered) (pc : s.pc = linkedAddress l)
    (stack : ∀ i < 13, (Access.write (frameSP s + BitVec.ofNat 64 (i * 8)) .double).permitted s.mem = true)
    (seqRead : (Access.read (s.reg 10 + 104) .double).permitted s.mem = true)
    (apart : ∀ j < 2096, ∀ i < 104, statePtr s + BitVec.ofNat 64 j ≠ frameSP s + BitVec.ofNat 64 i)
    (offCode : ∀ q, (s.mem.perm q).x = true ∨ (textRegion (bytePC l)).Contains q →
      ∀ i < 104, q ≠ frameSP s + BitVec.ofNat 64 i)
    (plan : Policy layout p) (tick : Nat) :
    ∃ mid out, ScheduledLocal layout p.ordinary l (linkedAddress l) entered
        (window plan tick (entryPrefix l)) (entryPrefix l) (wrapperObservations s (entryPrefix l)) mid ∧
      PeerLocalPath layout p.ordinary mid [plan (tick+(entryPrefix l).length)] [(callSite l .sequence).instr] out ∧
      NativeEffects entered out ∧ Started layout p l x sk s entered out := by
  obtain ⟨mid,out,ran,call,view,sys,ram,eff,perm⟩ := begin_sequence os.wrapper start.view start.caller pc
    stack seqRead _ (window_length plan tick _) (plan (tick+(entryPrefix l).length))
  obtain ⟨sp,ptr,mem⟩ := sequence_regs l s
  have kept : StateKept s.mem (sequenceCPU l s).mem (statePtr s) := by
    rw [mem];exact fun j h => saved_frame_cells s _ (apart j h)
  have reached := at_sequence pc (fun j hj i hi => by
    have h := apart (104+j) (by omega) i hi
    rw [BitVec.ofNat_add,← BitVec.add_assoc] at h
    exact h) view
  have next := start.retained os view sys ram perm
    (fun q h => by rw [mem];exact saved_frame_keeps s _ (offCode q (.inl h)))
    (fun q h => by rw [mem];exact saved_frame_keeps s _ (offCode q (.inr h)))
  exact ⟨mid,out,ran,call,eff,reached,next,kept,data.keep kept,ptr,
    by rw [sp,workPtr];bv_omega,data.sequence⟩

open Discv5.RLPUInt.RISCV64.Scheduled (Interleaved)
open Discv5.Reseed.RISCV64 (projectedCPU applyHistory)

theorem Started.payload (a : Started layout p l x sk s entered m)
    (g : SeedGrant layout p l (statePtr s) (workPtr s) m)
    (os : LoopPlatform layout p l (statePtr s) (workPtr s) s entered)
    (seen : ObservedWork layout (workPtr s))
    (space : (frameSP s).toNat + 2224 ≤ 2^64)
    (plan : Policy layout p) (tick : Nat) :
    ∃ last trace t q r history u v w z, EncodedSequence (storeLayout p) l x m last trace ∧
      VirtualState layout last t ∧ t.mem = (sequenceCPU l s).mem.writeBytes (workPtr s) (prefixBytes x 0) ∧
      Interleaved layout p.ordinary (storeLayout p) (sequenceBase l) m (during plan tick trace.length) trace q ∧
      NativeEffects m r ∧ Segment layout p l plan (tick+trace.length) t (slice l 18 1) q r ∧
      Rounds layout p l s entered (statePtr s) (workPtr s) x sk plan (tick+trace.length+1) (execute begins t) r
        x.entries.length history u v ∧
      (Segment layout p l plan (tick+trace.length+1+roundTicks history) u (slice l 19 2) v w ∧
        u.pc = linkedAddress l + 0x2a ∧ u.reg 9 = statePtr s ∧ (execute gate u).pc = linkedAddress l + 0x5e) ∧
      Segment layout p l plan (tick+trace.length+1+roundTicks history+2) (execute gate u) (slice l 33 5) w z ∧
      Ready layout p l s entered (execute payloadGuard (execute gate u)) z ∧
      LocalWrite (workPtr s) false (sequenceCPU l s).mem (execute payloadGuard (execute gate u)).mem ∧
      Measured l (statePtr s) (workPtr s) x sk s (execute payloadGuard (execute gate u)) := by
  obtain ⟨last,trace,t,q,r,history,u,v,w,z,run,projected,seed,actual,eff,index,path,check,step,after,touched,result⟩ :=
    encode_payload g os seen a.reached rfl space a.ready a.table a.ptr a.stack a.seq plan tick
  refine ⟨last,trace,t,q,r,history,u,v,w,z,run,projected,seed,actual,eff,index,path,check,step,after,touched,
    a.kept.trans result.kept,result.ptr,result.stack,result.size,result.prior,?_,result.proceed⟩
  intro large
  obtain ⟨pc,rc,frame⟩ := result.decline large
  exact ⟨pc,rc,frame.surround a.kept (fun _ _ => rfl)⟩
end Discv5.RecordBuild.RISCV64
