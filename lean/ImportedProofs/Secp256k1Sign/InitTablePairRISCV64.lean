import ImportedProofs.Secp256k1Sign.InitTableLayoutRISCV64

namespace Discv5.Init.RISCV64

open Crypto.RISCV64
open Discv5.Baseline (Address)
open Discv5.RecordBuild (stateAt)
open Discv5.RecordBuild.Change (Same window)
open EthLibIdentity.Cryptography.Secp256k1 (Fn)
open Discv5.EntrySet.RISCV64
open Discv5.Bucket.RISCV64 (Placement view)
open Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (VirtualState TranslatedMemory)
open Discv5.RISCV64.LinuxRAM (mappedBytes)

set_option maxRecDepth 40000
set_option maxHeartbeats 3000000
attribute [local irreducible] nodeId

variable {s t : CPU} {f : Frame} {l : LinkLayout} {c : Config} {d : Fn}
    {p : Placement} {layout : TranslatedMemory} {m n : RegisterMachine} {base : Address}

variable {b : Config} {z : Fn}

theorem IdentitySite.pair (h : IdentitySite f s c d) (k : IdentitySite f t b z) (pub : Public c b)
    (one : VirtualState layout m (invoke l f .identity s)) (two : VirtualState layout n (invoke l f .identity t))
    (left : EntryCall p base m s.mem
      ⟨c.seq,[]⟩ [idEntry] c.key)
    (right : EntryCall p base n t.mem
      ⟨b.seq,[]⟩ [idEntry] b.key) :
    ∃ u w tr, EntrySet.RISCV64.Completed base m u tr ∧
      EntrySet.RISCV64.Completed base n w tr ∧
      tr.length ≤ 14504 ∧ u.regs.get? .x10 = w.regs.get? .x10 := by
  rw [← pub.seq] at right
  have places := (h.positions (base := base) one).trans (k.positions two).symm
  exact left.pair right places

theorem PublicSite.pair (h : PublicSite f s c d) (k : PublicSite f t b z) (pub : Public c b)
    (ok : c.scalar = some d) (valid : b.scalar = some z)
    (one : VirtualState layout m (invoke l f .publicEntry s)) (two : VirtualState layout n (invoke l f .publicEntry t))
    (left : EntryCall p base m s.mem
      ⟨c.seq,[idEntry]⟩ [publicEntry d] c.key)
    (right : EntryCall p base n t.mem
      ⟨b.seq,[idEntry]⟩ [publicEntry z] b.key) :
    ∃ u w tr, EntrySet.RISCV64.Completed base m u tr ∧
      EntrySet.RISCV64.Completed base n w tr ∧
      tr.length ≤ 14504 ∧ u.regs.get? .x10 = w.regs.get? .x10 := by
  have key : publicEntry d = publicEntry z := by
    simp only [publicEntry,pub.key_bytes ok valid]
  rw [← pub.seq,← key] at right
  have places := (h.positions (base := base) one).trans (k.positions two).symm
  exact left.pair right places

theorem EndpointSite.pair (h : EndpointSite f s c d) (k : EndpointSite f t b z) (pub : Public c b)
    (ok : c.scalar = some d) (valid : b.scalar = some z)
    (one : VirtualState layout m (invoke l f .endpoint s)) (two : VirtualState layout n (invoke l f .endpoint t))
    (cfg : Slice s.mem f.config 152 c.byte) (other : Slice t.mem f.config 152 b.byte)
    (map : TableMap layout p f)
    (left : EndpointCall p base m s.mem
      ⟨c.seq,[idEntry,publicEntry d]⟩ c.writes c.key)
    (right : EndpointCall p base n t.mem
      ⟨b.seq,[idEntry,publicEntry z]⟩ b.writes b.key) :
    ∃ u w tr, SetEndpoint.RISCV64.Completed p base m u tr ∧
      SetEndpoint.RISCV64.Completed p base n w tr ∧
      tr.length ≤ 29089 ∧ u.regs.get? .x10 = w.regs.get? .x10 := by
  have key : publicEntry d = publicEntry z := by
    simp only [publicEntry,pub.key_bytes ok valid]
  rw [← pub.seq,← key,← pub.toSameConfig.writes] at right
  have places := (h.positions (base := base) one).trans (k.positions two).symm
  have first := h.read (l := l) cfg map one
  have second := k.read (l := l) other map two
  refine left.pair right places ?_ ?_ rfl
  · rw [first.tag,second.tag,pub.family]
  · rw [first.number,second.number,pub.port]

end Discv5.Init.RISCV64
