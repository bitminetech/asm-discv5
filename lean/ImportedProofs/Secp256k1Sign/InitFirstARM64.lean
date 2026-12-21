import ImportedProofs.Secp256k1Sign.InitPublishPairARM64

namespace Discv5.Init.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address)
open Discv5.RecordBuild (stateAt)
open AES128GHASH.RV64 (octets)

set_option maxRecDepth 35000
set_option maxHeartbeats 2200000

variable {s t : State} {f : Frame} {l : LinkLayout} {c : Config}

structure Staging (f : Frame) (s : State) : Prop where
  sitePC : At f s (site .stage)
  dst : s.readReg64 .x0 = f.stage
  len : s.readReg64 .x1 = 2096

theorem first (s : State) (live : s.status = .Running)
    (access : Discv5.Imported.Secp256k1LiftX.ARM64.SaveAccess s) :
    Staging (frame s) (runDecoded prepare s) := by
  obtain ⟨h,dst,len⟩ := opening_at s live access
  exact ⟨h,dst,len⟩

theorem Staging.pair (h : Staging f s) (k : Staging f t)
    (left : Zero.ARM64.Entry (invoke l f .stage s))
    (right : Zero.ARM64.Entry (invoke l f .stage t)) :
    ∃ u v tr, Zeroed 2096 (invoke l f .stage s) u tr ∧
      Zeroed 2096 (invoke l f .stage t) v tr := by
  apply zero_pair left right (h.sitePC.public_zero k.sitePC (h.dst.trans k.dst.symm)
    (h.len.trans k.len.symm))
  · exact congrArg BitVec.toNat h.len
  · exact congrArg BitVec.toNat k.len

structure KeySite (f : Frame) (s : State) : Prop where
  sitePC : At f s (site .publicKey)
  src : s.readReg64 .x0 = f.config
  dst : s.readReg64 .x1 = f.stage + 32
  zero : ∀ i < 2096, stateAt s.mem f.stage i = 0

theorem Staging.cleared {tr} (h : Staging f s)
    (entry : Zero.ARM64.Entry (invoke l f .stage s))
    (done : Zeroed 2096 (invoke l f .stage s) t tr) :
    KeySite f (runDecoded keyArgs t) := by
  have pos := done.after h.sitePC entry
  obtain ⟨here,mem,src,dst⟩ := At.key_call pos
  refine ⟨here,src,dst,?_⟩
  rw [mem]
  have clear := done.2.2
  change Cleared 2096 id (invoke l f .stage s).mem.read8 t.mem.read8 (s.readReg64 .x0) at clear
  rw [h.dst] at clear
  exact clear.zero

theorem KeySite.bytes (h : KeySite f s) (data : Slice s.mem f.config 152 c.byte) :
    octets (invoke l f .publicKey s).mem ((invoke l f .publicKey s).readReg64 .x0) 32 = c.key.toList := by
  change octets s.mem (s.readReg64 .x0) 32 = _
  rw [h.src]
  exact data.config_key.octets

theorem KeySite.together (h : KeySite f s) (k : KeySite f t) :
    KeyCall.Together (invoke l f .publicKey s) (invoke l f .publicKey t) := by
  refine ⟨h.sitePC.stack.trans k.sitePC.stack.symm,?_,
    (h.sitePC.link (l := l)).trans (k.sitePC.link (l := l)).symm⟩
  intro r hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl
  · exact h.src.trans k.src.symm
  · exact h.dst.trans k.dst.symm

end Discv5.Init.ARM64
