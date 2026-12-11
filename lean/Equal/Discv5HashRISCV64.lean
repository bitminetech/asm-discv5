import Requirements.Discv5HashRISCV64

namespace Discv5.Hash.RISCV64
open LeanRV64D
open Discv5.Baseline (Requirements Equal)
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Copy.RISCV64 (Placement)
open Discv5.Reseed.RISCV64 (TranslatedMemory PeerWrite physicalDigest NativeEffects)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
set_option maxHeartbeats 4500000
set_option maxRecDepth 1000000

theorem baseline : Equal requirements where
  reference := ⟨fun s length => Crypto.Reference.sha256_matches_fips (hashMessage s) length,
    fun _ _ _ _ _ _ _ entry ran => (serial_hash entry ran).2.1⟩
  abi := fun _ _ _ _ _ _ _ entry ran => (serial_hash entry ran).1
  memorySafety := by
    constructor
    · exact fun _ _ _ _ _ _ _ entry ran => (serial_hash entry ran).2.2.1
    · intro layout ordinary p linked s m schedule entry
      obtain ⟨final,events,ran,_,_,_,frame⟩ := native_hash entry schedule
      exact ⟨final,events,ran,frame⟩
  termination := by
    constructor
    · intro layout p linked s m entry
      obtain ⟨final,events,ran,_⟩ := native_hash entry (noPeers layout layout.owned linked s)
      exact ⟨final,events,ran⟩
    · intro layout linked s m left right a b ran other
      exact ⟨HashNativeRun.deterministic ran other,
        HashNativeRun.public_events ⟨rfl,rfl,rfl,Iff.rfl,rfl,rfl⟩ ran other⟩
  concurrency := by
    intro layout ordinary p linked s m schedule entry
    obtain ⟨final,events,ran,abi,digest,_,frame⟩ := native_hash entry schedule
    exact ⟨final,events,ran,abi,digest,frame⟩
  publicTrace := fun _ _ _ _ _ _ _ _ _ _ _ _ _ same l r => HashNativeRun.public_events same l r
  disclosure := by
    intro layout p linked s t m n left right first second a b message same ra rb
    rw [(serial_hash a ra).2.1,(serial_hash b rb).2.1]
    unfold hashReference
    rw [message]
    by_cases selected : s.reg 13 = 0
    · rw [if_pos selected,if_pos (same.mp selected)]
    · rw [if_neg selected,if_neg (fun h => selected (same.mpr h))]
  timing := fun cost _ _ _ _ _ _ _ _ _ _ _ _ _ same l r =>
    congrArg (fun obs : List Access => (obs.map cost).sum) (HashNativeRun.public_events same l r)
  effects := by
    constructor
    · exact fun _ _ _ _ _ _ _ entry ran => (serial_hash entry ran).2.2.2
    · exact fun _ _ _ _ _ _ _ _ ran => HashNativeRun.nativeEffects ran

end Discv5.Hash.RISCV64

theorem RISCV64.discv5_hash.equal :
    Discv5.Baseline.Equal Discv5.Hash.RISCV64.requirements :=
  Discv5.Hash.RISCV64.baseline
