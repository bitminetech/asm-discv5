import ImportedProofs.Secp256k1Sign.InitTableLayoutX86_64

namespace Discv5.Init.X86_64

open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)
open Discv5.Baseline (Address)
open Discv5.RecordBuild (stateAt)
open Discv5.RecordBuild.Change (Same window)
open EthLibIdentity.Cryptography.Secp256k1 (Fn)
open Discv5.EntrySet.X86_64

set_option maxRecDepth 40000
set_option maxHeartbeats 3000000
attribute [local irreducible] nodeId

variable {s t : Cpu} {f : Frame} {l : LinkLayout} {c : Config} {d : Fn}
    {g : Grants}

variable {b : Config} {z : Fn} {a : Grants}

theorem IdentitySite.pair (h : IdentitySite f s c d) (k : IdentitySite f t b z) (pub : Public c b)
    (left : EntryCall g (invoke l f .identity s) (byteView s.mem)
      ⟨c.seq,[]⟩ [idEntry] c.key)
    (right : EntryCall a (invoke l f .identity t) (byteView t.mem)
      ⟨b.seq,[]⟩ [idEntry] b.key) :
    ∃ u w tr, EntrySet.X86_64.Completed (invoke l f .identity s) u tr ∧
      EntrySet.X86_64.Completed (invoke l f .identity t) w tr ∧
      tr.length ≤ 6500 ∧ u.regs.rax = w.regs.rax := by
  rw [← pub.seq] at right
  have places := (h.positions (l := l)).trans (k.positions (l := l)).symm
  exact left.pair right places

theorem PublicSite.pair (h : PublicSite f s c d) (k : PublicSite f t b z) (pub : Public c b)
    (ok : c.scalar = some d) (valid : b.scalar = some z)
    (left : EntryCall g (invoke l f .publicEntry s) (byteView s.mem)
      ⟨c.seq,[idEntry]⟩ [publicEntry d] c.key)
    (right : EntryCall a (invoke l f .publicEntry t) (byteView t.mem)
      ⟨b.seq,[idEntry]⟩ [publicEntry z] b.key) :
    ∃ u w tr, EntrySet.X86_64.Completed (invoke l f .publicEntry s) u tr ∧
      EntrySet.X86_64.Completed (invoke l f .publicEntry t) w tr ∧
      tr.length ≤ 6500 ∧ u.regs.rax = w.regs.rax := by
  have key : publicEntry d = publicEntry z := by
    simp only [publicEntry,pub.key_bytes ok valid]
  rw [← pub.seq,← key] at right
  have places := (h.positions (l := l)).trans (k.positions (l := l)).symm
  exact left.pair right places

theorem EndpointSite.pair (h : EndpointSite f s c d) (k : EndpointSite f t b z) (pub : Public c b)
    (ok : c.scalar = some d) (valid : b.scalar = some z)
    (cfg : Slice (byteView s.mem) f.config 152 c.byte) (other : Slice (byteView t.mem) f.config 152 b.byte)
    (off : OffLink f f.config 152)
    (left : EndpointCall g (invoke l f .endpoint s) (byteView s.mem)
      ⟨c.seq,[idEntry,publicEntry d]⟩ c.writes c.key)
    (right : EndpointCall a (invoke l f .endpoint t) (byteView t.mem)
      ⟨b.seq,[idEntry,publicEntry z]⟩ b.writes b.key) :
    ∃ u w tr, SetEndpoint.X86_64.Completed g (invoke l f .endpoint s) u tr ∧
      SetEndpoint.X86_64.Completed a (invoke l f .endpoint t) w tr ∧
      tr.length ≤ 13200 ∧ u.regs.rax = w.regs.rax := by
  have key : publicEntry d = publicEntry z := by
    simp only [publicEntry,pub.key_bytes ok valid]
  rw [← pub.seq,← key,← pub.toSameConfig.writes] at right
  have places := (h.positions (l := l)).trans (k.positions (l := l)).symm
  have first := h.read (l := l) cfg off
  have second := k.read (l := l) other off
  refine left.pair right places ?_ ?_
  · rw [first.tag,second.tag,pub.family]
  · rw [first.number,second.number,pub.port]

end Discv5.Init.X86_64
