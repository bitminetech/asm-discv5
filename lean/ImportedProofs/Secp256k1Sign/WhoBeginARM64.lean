import ImportedProofs.Secp256k1Sign.WhoArrivalARM64
import ImportedProofs.Secp256k1Sign.WhoSampledARM64

namespace Discv5.OnWhoareyou.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Secp256k1.PublicKey.ARM64 (frame)
open Discv5.SendMessage (Within)
open Discv5.Init.ARM64.KeyCall (Return budget)
open Discv5.Random.ARM64 (BranchWords callerStackRegion)

set_option maxHeartbeats 3000000
set_option maxRecDepth 42000
attribute [local irreducible] keyContext publicKey ephemeral invokeSite

structure KeyGrants (l : LinkLayout) (s : State) (i : Input) (j : Nat)
    (sha copy : BitVec 64) (calls : BranchWords) (u : State) : Prop where
  stack : Within (callerStackRegion u) i.layout.stack
  grant : Random.ARM64.Entry (target l s.pc .drawKey) sha copy calls u
  next : ∀ v xs, Drew l s i sha copy calls u v xs →
    Init.ARM64.KeyCall.Ready (target l s.pc .publicKey) (invokeSite l .publicKey v) ∧
    Within (frame (invokeSite l .publicKey v)) i.layout.stack

variable {l : LinkLayout} {s u v : State} {i : Input} {j : Nat} {t : State}
    {trace : List RequestFind.ARM64.Access}

def drawEntry (l : LinkLayout) (v : State) := invokeSite l .drawKey v

theorem Arrived.scalar {sha copy : BitVec 64} {calls : BranchWords}
    (h : Arrived l s i t trace) (o : Opening l s i) (w : waiting i = some j)
    (site : u = drawEntry l (dispatch l i t))
    (read : (dispatch l i t).mem.canRead (i.layout.scratch.base + 8) 8 = true)
    (assets : KeyGrants l s i j sha copy calls u) :
    ScalarStart l s i j sha copy calls u ∧ PacketEncode.SameBytes i.mem u.mem i.layout.actions := by
  obtain ⟨call,mem⟩ := h.gate.draw w read l
  have atCall : DrawKey l s i j u := by rw [site]; exact call
  have keep : ∀ q, held i q ∨ i.layout.actions.Contains q → u.mem.read8 q = i.mem.read8 q := by
    intro q seen
    rw [site,drawEntry,mem]
    exact h.kept q seen
  exact ⟨⟨atCall,o.valid,o.input,w,fun q hit => keep q (.inl hit),
    assets.stack,assets.grant,assets.next⟩,
    o.valid.actions.1,fun q hit => keep q (.inr hit)⟩

end Discv5.OnWhoareyou.ARM64
