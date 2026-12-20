import ImportedProofs.Secp256k1Sign.RecordLoopUpdateX86_64
import ImportedProofs.Secp256k1Sign.RecordLoopFrameX86_64
import ImportedProofs.Secp256k1Sign.RecordSeedX86_64
import ImportedProofs.Secp256k1Sign.RecordGuardX86_64

namespace Discv5.RecordBuild.X86_64
open X86
open Crypto.X86_64 (byteView)
open Discv5.Baseline (Region)
open Discv5.RLPUInt.X86_64 (Entry Authority code output continuation returnSlot ImageLoaded)

set_option maxRecDepth 34000
set_option maxHeartbeats 2000000

open Crypto.ChaCha20.X86_64 (execute)

variable {l : LinkLayout} {base state work : Val} {s : Cpu} {x : Input} {sk : Vector UInt8 32}
    {a : Authority} {auth : RLPBytes.X86_64.Authority}

structure Measured (base state work : Val) (x : Input) (sk : Vector UInt8 32)
    (s v : Cpu) : Prop where
  kept : StateKept (byteView s.mem) (byteView v.mem) state
  ptr : v.regs.rbx = state
  stack : v.regs.rsp = work
  live : v.ms = none
  direction : v.flags.df = false
  size : v.regs.rbp = BitVec.ofNat 64 (payload x).length
  prior : Buffer (byteView v.mem) work (payload x)
  decline : 233 < (payload x).length → v.rip = base + 327 ∧
    EndResult (byteView s.mem) (byteView v.mem) state v.regs.rax x sk
  proceed : (payload x).length ≤ 233 → v.rip = base + listStart .content

theorem encode_payload (g : SeedGrant a base state work s) (tableOK : StateInput (byteView s.mem) state x sk)
    (ptr : s.regs.rbx = state) (dst : s.regs.rdi = work) (sp : s.regs.rsp + 8#64 = work)
    (seq : s.regs.rsi = x.seq.toBitVec) (ret : continuation s = base + 32)
    (grant : LoopGrant auth base state work) (target : canonical (base + 327) = true) :
    ∃ t events history u, EncodedSequence a x s t events ∧
      Rounds auth l base state work x sk (step initIndex t) x.entries.length history u ∧
      Head base state work x sk x.entries.length (base + 95) (payload x) (execute gate u) ∧
      LocalWrite work true (byteView s.mem) (byteView (execute payloadGuard (execute gate u)).mem) ∧
      Measured base state work x sk s (execute payloadGuard (execute gate u)) := by
  obtain ⟨t,events,run,preserve,touched,head⟩ := seed_fields g tableOK ptr dst sp seq ret
  obtain ⟨history,u,path,test,last⟩ := encode_fields l head grant
  obtain ⟨ip,mem,live,stack,st,dir,rc,size⟩ := payload_guard last.live last.atPC
    (payload_space x tableOK.valid) target (by rw [last.stack];exact last.cursor)
  have localChange : LocalWrite work true (byteView s.mem) (byteView (execute payloadGuard (execute gate u)).mem) := by
    rw [mem,test]
    exact touched.trans (path.local_write grant)
  have kept : StateKept (byteView s.mem) (byteView (execute payloadGuard (execute gate u)).mem) state := by
    rw [mem,test];exact preserve.trans (path.state_kept grant)
  refine ⟨t,events,history,u,run,path,last,localChange,kept,st.trans last.stateReg,stack.trans last.stack,
    live,dir.trans last.direction,size,by rw [mem];exact last.prior,?_,?_⟩
  · intro big
    rw [ip,if_pos big,rc];exact ⟨rfl,early_result big kept⟩
  · intro small
    rw [ip,if_neg (Nat.not_lt.mpr small)];rfl

end Discv5.RecordBuild.X86_64
