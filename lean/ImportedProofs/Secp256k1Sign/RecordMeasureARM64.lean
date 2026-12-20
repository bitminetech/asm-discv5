import ImportedProofs.Secp256k1Sign.RecordLoopUpdateARM64
import ImportedProofs.Secp256k1Sign.RecordLoopFrameARM64
import ImportedProofs.Secp256k1Sign.RecordSeedARM64
import ImportedProofs.Secp256k1Sign.RecordGuardARM64

namespace Discv5.RecordBuild.ARM64
open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address Region)
open Discv5.RLPUInt.ARM64 (Entry ImageLoaded output code continuation)

set_option maxRecDepth 32000
set_option maxHeartbeats 2400000

variable {l : LinkLayout} {base state work : Address} {s : State} {x : Input} {sk : Vector UInt8 32}

structure Measured (base state work : Address) (x : Input) (sk : Vector UInt8 32)
    (s v : State) : Prop where
  kept : StateKept s.mem v.mem state
  ptr : v.readReg64 .x19 = state
  stack : v.sp = work
  live : v.status = .Running
  size : v.readReg64 .x20 = BitVec.ofNat 64 (payload x).length
  prior : Buffer v.mem work (payload x)
  decline : 233 < (payload x).length → v.pc = base + 0x120 ∧ EndResult s.mem v.mem state (v.readReg64 .x0) x sk
  proceed : (payload x).length ≤ 233 → v.pc = base + listStart .content

theorem encode_payload (g : SeedGrant l base state work s)
    (tableOK : StateInput s.mem state x sk) (ptr : s.readReg64 .x19 = state)
    (dst : (output s).base = work) (sp : s.sp = work)
    (seq : RLPUInt.ARM64.length s = x.seq.toBitVec) (ret : continuation s = base + 0x30)
    (word : s.mem.canRead (state + 496) 8 = true) :
    ∃ t events history u, EncodedSequence x s t events ∧
      Rounds l base state work x sk (beginLoop t) x.entries.length history u ∧
      LoopHead base state work x sk x.entries.length (payload x) u ∧
      LocalWrite work false s.mem (runDecoded payloadGuard u).mem ∧
      Measured base state work x sk s (runDecoded payloadGuard u) := by
  obtain ⟨t,events,run,preserve,touched,head,grant⟩ := seed_fields g tableOK ptr dst sp seq ret word
  obtain ⟨history,u,path,last,_⟩ := encode_fields head grant
  have pc : u.pc = base + 0x60 := by rw [last.pc,atLoop,Nat.sub_self,if_pos rfl]
  obtain ⟨ip,mem,live,stack,st,rc,size⟩ := payload_guard pc (payload_space x tableOK.valid)
    (by rw [last.stack];exact last.cursor)
  have localChange : LocalWrite work false s.mem (runDecoded payloadGuard u).mem := by
    rw [mem]
    exact touched.trans (path.local_write)
  have kept : StateKept s.mem (runDecoded payloadGuard u).mem state := by
    rw [mem];exact preserve.trans (path.state_kept g.toSpace)
  refine ⟨t,events,history,u,run,path,last,localChange,kept,st.trans last.stateReg,stack.trans last.stack,
    live.trans last.live,size,by rw [mem];exact last.prior,?_,?_⟩
  · intro big
    rw [ip,if_pos big,rc];exact ⟨rfl,early_result big kept⟩
  · intro small
    rw [ip,if_neg (Nat.not_lt.mpr small)];rfl

end Discv5.RecordBuild.ARM64
