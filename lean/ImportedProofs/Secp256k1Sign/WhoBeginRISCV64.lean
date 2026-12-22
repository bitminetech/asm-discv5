import ImportedProofs.Secp256k1Sign.WhoArrivalRISCV64
import ImportedProofs.Secp256k1Sign.WhoSampledRISCV64

namespace Discv5.OnWhoareyou.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Init.RISCV64.KeyCall (CallIn Environment Return fullStack)
open Discv5.PacketEncode.RISCV64 (translation ramView)
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.Reseed.RISCV64 (VirtualState)
open Discv5.SendMessage (Within)
open Crypto.ARM64.Imported (caller_region_contains_offset)

set_option maxHeartbeats 2300000
set_option maxRecDepth 32000
attribute [local irreducible] keyContext publicKey ephemeral

structure KeyGrants (p : Placement) (a : DrawSpace) (link : Hash.RISCV64.LinkedImage)
    (l : LinkLayout) (s : CPU) (i : Input) (j : Nat) (u : CPU) (m : RegisterMachine) : Prop where
  visible : ∀ q, i.layout.actions.Contains q → a.seen q
  grant : DrawGrant p a link i u m

variable {l : LinkLayout} {s u v : CPU} {i : Input} {j : Nat} {b : Reseed.RISCV64.TranslatedMemory} {p : Placement} {m n r : RegisterMachine}
    {trace : List RequestFind.RISCV64.Access}

def drawEntry (l : LinkLayout) (s : CPU) (v : CPU) := entryState l .drawKey s.pc (prepareDraw v .key)

theorem Arrived.scalar {a : DrawSpace} {link : Hash.RISCV64.LinkedImage}
    (h : Arrived b p l s m i n trace) (o : Opening b p l s m i) (w : waiting i = some j)
    (site : u = drawEntry l s (dispatch i (RecordChange.RISCV64.projection b n (toLookup l s))))
    (assets : KeyGrants p a link l s i j u r) :
    ScalarStart p a link l s i j u r ∧ PacketEncode.SameBytes i.mem (ramView p r) i.layout.actions := by
  obtain ⟨_,call,mem⟩ := h.gate.draw w l
  have atCall : DrawKey l s i j u := by rw [site]; exact call
  have keep : ∀ q, held i q ∨ i.layout.actions.Contains q → (ramView p r).read8 q = i.mem.read8 q := by
    intro q seen
    have visible := seen.elim (assets.grant.visible q) (assets.visible q)
    have same := assets.grant.entry.entry.view.ram q visible
    rw [site] at same
    apply same.trans
    rw [drawEntry,mem]
    exact h.kept q seen
  exact ⟨⟨atCall,o.valid,o.input,w,fun q hit => keep q (.inl hit),
    assets.grant⟩,
    o.valid.actions.1,fun q hit => keep q (.inr hit)⟩

end Discv5.OnWhoareyou.RISCV64
