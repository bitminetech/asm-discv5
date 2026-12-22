import ImportedProofs.Secp256k1Sign.WhoRetain
import ImportedProofs.Secp256k1Sign.WhoIdleARM64
import ImportedProofs.Secp256k1Sign.WhoSelectedARM64

namespace Discv5.OnWhoareyou.ARM64
open Arm64
open Discv5.Baseline
open Discv5.SendMessage (Generator)
open Discv5.Random.ARM64

set_option maxRecDepth 18000
set_option maxHeartbeats 2200000

variable {i : Input} {s : State}

theorem draw_actions {base sha copy calls} {site : Sample}
    (state : s.readReg64 .x0 = i.layout.state)
    (dest : callerOutputRegion s = site.region i)
    (entry : Entry base sha copy calls s)
    {t events} (run : Completed base sha copy calls s t events) (valid : i.layout.Valid i.send)
    (sub : SendMessage.Within (callerStackRegion s) i.layout.stack) :
    PacketEncode.SameBytes s.mem t.mem i.layout.actions := by
  have keep := (ARM64.discv5_random.equal.memorySafety _ _ _ _ _ _ _ entry run).1
  have pos : callerCounterRegion s = i.layout.cursor := by
    unfold callerCounterRegion
    rw [state]
    rfl
  refine ⟨valid.actions.1,?_⟩
  intro q seen
  have away := site.outside valid sub seen
  have outside : ¬(callerStackRegion s).Contains q := fun b => away (.inl b)
  have count : ¬(callerCounterRegion s).Contains q := by rw [pos]; exact fun b => away (.inr (.inl b))
  have buffer : ¬(callerOutputRegion s).Contains q := by rw [dest]; exact fun b => away (.inr (.inr b))
  exact Crypto.ARM64.Imported.read8_of_cell q (keep q outside count buffer)

end Discv5.OnWhoareyou.ARM64

namespace Discv5.OnWhoareyou.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Init.ARM64.KeyCall
open Discv5.Random.ARM64 (callerOutputRegion callerStackRegion)

set_option maxRecDepth 42000
set_option maxHeartbeats 3200000
attribute [local irreducible] keyContext publicKey ephemeral

variable {s t u v : State} {i k : Input} {j : Nat} {l : LinkLayout}

open Crypto.Secp256k1.PublicKey.ARM64 (frame output)
open Discv5.SendMessage (Within)

theorem PointCall.actions {events} (h : PointCall l s i j u)
    (r : Return (target l s.pc .publicKey) u v (keyContext i) events)
    (valid : i.layout.Valid i.send) (stack : Within (frame u) i.layout.stack) :
    PacketEncode.SameBytes u.mem v.mem i.layout.actions := by
  have area : Crypto.Secp256k1.PublicKey.ARM64.output u = pointArea i := by rw [Crypto.Secp256k1.PublicKey.ARM64.output,h.output]; rfl
  refine ⟨valid.actions.1,?_⟩
  intro p seen
  have off := point_outside valid seen
  exact read8_of_cell p (r.frame p (fun hit => hit.elim (outside_actions valid stack seen)
      (fun b => off (area ▸ b))))

end Discv5.OnWhoareyou.ARM64
