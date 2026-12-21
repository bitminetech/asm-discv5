import ImportedProofs.Secp256k1Sign.InitTableLayoutARM64

namespace Discv5.Init.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address)
open Discv5.RecordBuild (stateAt)
open Discv5.RecordBuild.Change (Same window)
open EthLibIdentity.Cryptography.Secp256k1 (Fn)
open Discv5.EntrySet.ARM64

set_option maxRecDepth 40000
set_option maxHeartbeats 3000000
attribute [local irreducible] nodeId

variable {s t : State} {f : Frame} {l : LinkLayout} {c : Config} {d : Fn}


variable {b : Config} {z : Fn}

theorem IdentitySite.pair (h : IdentitySite f s c d) (k : IdentitySite f t b z) (pub : Public c b)
    (left : EntryCall (invoke l f .identity s) s.mem
      ⟨c.seq,[]⟩ [idEntry] c.key)
    (right : EntryCall (invoke l f .identity t) t.mem
      ⟨b.seq,[]⟩ [idEntry] b.key) :
    ∃ u w tr, EntrySet.ARM64.Completed (invoke l f .identity s) u tr ∧
      EntrySet.ARM64.Completed (invoke l f .identity t) w tr ∧
      tr.length ≤ 6500 ∧ u.readReg64 .x0 = w.readReg64 .x0 := by
  rw [← pub.seq] at right
  have places := (h.positions (l := l)).trans (k.positions (l := l)).symm
  exact left.pair right places

theorem PublicSite.pair (h : PublicSite f s c d) (k : PublicSite f t b z) (pub : Public c b)
    (ok : c.scalar = some d) (valid : b.scalar = some z)
    (left : EntryCall (invoke l f .publicEntry s) s.mem
      ⟨c.seq,[idEntry]⟩ [publicEntry d] c.key)
    (right : EntryCall (invoke l f .publicEntry t) t.mem
      ⟨b.seq,[idEntry]⟩ [publicEntry z] b.key) :
    ∃ u w tr, EntrySet.ARM64.Completed (invoke l f .publicEntry s) u tr ∧
      EntrySet.ARM64.Completed (invoke l f .publicEntry t) w tr ∧
      tr.length ≤ 6500 ∧ u.readReg64 .x0 = w.readReg64 .x0 := by
  have key : publicEntry d = publicEntry z := by
    simp only [publicEntry,pub.key_bytes ok valid]
  rw [← pub.seq,← key] at right
  have places := (h.positions (l := l)).trans (k.positions (l := l)).symm
  exact left.pair right places

theorem EndpointSite.pair (h : EndpointSite f s c d) (k : EndpointSite f t b z) (pub : Public c b)
    (ok : c.scalar = some d) (valid : b.scalar = some z)
    (cfg : Slice s.mem f.config 152 c.byte) (other : Slice t.mem f.config 152 b.byte)
    (left : EndpointCall (invoke l f .endpoint s) s.mem
      ⟨c.seq,[idEntry,publicEntry d]⟩ c.writes c.key)
    (right : EndpointCall (invoke l f .endpoint t) t.mem
      ⟨b.seq,[idEntry,publicEntry z]⟩ b.writes b.key) :
    ∃ u w tr, SetEndpoint.ARM64.Completed (invoke l f .endpoint s) u tr ∧
      SetEndpoint.ARM64.Completed (invoke l f .endpoint t) w tr ∧
      tr.length ≤ 13200 ∧ u.readReg64 .x0 = w.readReg64 .x0 := by
  have key : publicEntry d = publicEntry z := by
    simp only [publicEntry,pub.key_bytes ok valid]
  rw [← pub.seq,← key,← pub.toSameConfig.writes] at right
  have places := (h.positions (l := l)).trans (k.positions (l := l)).symm
  have first := h.read (l := l) cfg
  have second := k.read (l := l) other
  refine left.pair right places ?_ ?_
  · rw [first.tag,second.tag,pub.family]
  · rw [first.number,second.number,pub.port]

end Discv5.Init.ARM64
