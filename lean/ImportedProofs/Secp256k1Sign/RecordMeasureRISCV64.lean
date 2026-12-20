import ImportedProofs.Secp256k1Sign.RecordLoopUpdateRISCV64
import ImportedProofs.Secp256k1Sign.RecordLoopFrameRISCV64
import ImportedProofs.Secp256k1Sign.RecordSeedRISCV64
import ImportedProofs.Secp256k1Sign.RecordGuardRISCV64

namespace Discv5.RecordBuild.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Baseline (Region)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState NativeEffects PeerWrite projectedCPU applyHistory)
open Discv5.Copy.RISCV64 (Placement)
open Discv5.RLPUInt.RISCV64 (pointer inputValue link output result textRegion Entry CodeLoaded LinuxBoundary)
open Discv5.RLPUInt.RISCV64.Scheduled (Authority Interleaved)

set_option maxRecDepth 35000
set_option maxHeartbeats 2600000

variable {layout : TranslatedMemory} {p : Placement} {l : LinkLayout} {state work : Addr}
  {initial s t : CPU} {entered m u : RegisterMachine} {x : Input} {sk : Vector UInt8 32}

structure Measured (l : LinkLayout) (state work : Addr) (x : Input) (sk : Vector UInt8 32)
    (s v : CPU) : Prop where
  kept : StateKept s.mem v.mem state
  ptr : v.reg 9 = state
  stack : v.reg 2 + 112 = work
  size : v.reg 18 = BitVec.ofNat 64 (payload x).length
  prior : Buffer v.mem work (payload x)
  decline : 233 < (payload x).length → v.pc = linkedAddress l + 0xfa ∧ EndResult s.mem v.mem state (v.reg 10) x sk
  proceed : (payload x).length ≤ 233 → v.pc = linkedAddress l + BitVec.ofNat 64 (listStart .content)

theorem encode_payload (g : SeedGrant layout p l state work m)
    (os : LoopPlatform layout p l state work initial entered) (seen : ObservedWork layout work)
    (atCall : AtSequence l initial m) (dst : frameSP initial + 112 = work)
    (space : (frameSP initial).toNat + 2224 ≤ 2^64)
    (ready : Ready layout p l initial entered s m) (tableOK : StateInput s.mem state x sk)
    (ptr : s.reg 9 = state) (sp : s.reg 2 = work - 112)
    (seq : initial.mem.read64 (initial.reg 10 + 104) = x.seq.toBitVec)
    (plan : Policy layout p) (tick : Nat) :
    ∃ last trace t q r history u v w z, EncodedSequence (storeLayout p) l x m last trace ∧
      VirtualState layout last t ∧ t.mem = s.mem.writeBytes work (prefixBytes x 0) ∧
      Interleaved layout p.ordinary (storeLayout p) (sequenceBase l) m (during plan tick trace.length) trace q ∧
      NativeEffects m r ∧ Segment layout p l plan (tick+trace.length) t (slice l 18 1) q r ∧
      Rounds layout p l initial entered state work x sk plan (tick+trace.length+1) (execute begins t) r
        x.entries.length history u v ∧
      (Segment layout p l plan (tick+trace.length+1+roundTicks history) u (slice l 19 2) v w ∧
        u.pc = linkedAddress l + 0x2a ∧ u.reg 9 = state ∧ (execute gate u).pc = linkedAddress l + 0x5e) ∧
      Segment layout p l plan (tick+trace.length+1+roundTicks history+2) (execute gate u) (slice l 33 5) w z ∧
      Ready layout p l initial entered (execute payloadGuard (execute gate u)) z ∧
      LocalWrite work false s.mem (execute payloadGuard (execute gate u)).mem ∧
      Measured l state work x sk s (execute payloadGuard (execute gate u)) := by
  obtain ⟨last,trace,t,q,r,run,projected,seed,actual,eff,index,preserve,touched,head⟩ :=
    seed_fields g os seen atCall dst space ready tableOK ptr sp seq plan tick
  obtain ⟨history,u,v,w,path,stop,check,done⟩ := encode_fields head os seen plan (tick+trace.length+1)
  obtain ⟨_,stay,_,_⟩ := gate_effect stop.ready.caller stop.atPC stop.table stop.stateReg
    stop.index (Nat.le_refl _) (os.word _ stop.ready.perms)
  have top : (execute gate u).reg 2 + 112 = work := by rw [done.stack];bv_omega
  obtain ⟨ops,ip,mem,stack,st,rc,size⟩ := payload_guard done.ready.caller done.atPC
    (payload_space x tableOK.valid) (by rw [top];exact done.cursor)
  obtain ⟨z,step,after,_⟩ := done.ready.linear os ops mem _
    (window_length plan (tick+trace.length+1+roundTicks history+2) _)
  have localChange : LocalWrite work false s.mem (execute payloadGuard (execute gate u)).mem := by
    rw [mem,stay.memory]
    exact touched.trans (path.local_write os)
  have kept : StateKept s.mem (execute payloadGuard (execute gate u)).mem state := by
    rw [mem,stay.memory];exact preserve.trans (path.state_kept os)
  refine ⟨last,trace,t,q,r,history,u,v,w,z,run,projected,seed,actual,eff,index,path,
    ⟨check,stop.atPC,stop.stateReg,done.atPC⟩,step,after,localChange,kept,
    st.trans done.stateReg,by rw [stack];exact top,size,by rw [mem];exact done.prior,?_,?_⟩
  · intro big
    rw [ip,if_pos big,rc];exact ⟨rfl,early_result big kept⟩
  · intro small
    rw [ip,if_neg (Nat.not_lt.mpr small)];rfl

end Discv5.RecordBuild.RISCV64
