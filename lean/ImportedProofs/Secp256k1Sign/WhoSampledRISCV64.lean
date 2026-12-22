import ImportedProofs.Secp256k1Sign.WhoRetainRISCV64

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

variable {s t u v x y : CPU} {l : LinkLayout} {i k : Input} {j : Nat}
  {p q : Placement} {link : Hash.RISCV64.LinkedImage} {a b : DrawSpace}
  {m n r z : RegisterMachine} {xs : List Access}

open PacketEncode (SameBytes)

theorem Drawn.actions {policy} {c : CallIn (target l s.pc .publicKey) policy} {env out tr}
    (h : Drawn p a link l s i j u m n xs x) (cpu : c.cpu = publicEntry l s x)
    (stack : Within (fullStack c.cpu) i.layout.stack) (run : Return c env (keyContext i) out tr)
    (visible : ∀ q, i.layout.actions.Contains q → a.seen q) :
    SameBytes (ramView p m) out.1.mem i.layout.actions := by
  have call : PointCall l s i j c.cpu := by rw [cpu]; exact h.call
  have first := draw_actions (site := .key) h.start.site.source h.start.site.dest h.start.site.len
    h.start.grant.entry h.draw.1 h.start.valid visible h.start.grant.stack
  have second := call.actions run h.start.valid stack
  refine first.trans (PacketEncode.SameBytes.trans ?_ second)
  obtain ⟨_,_,mem⟩ := h.next.point h.pc l
  rw [cpu]
  refine ⟨h.start.valid.actions.1,?_⟩
  intro q seen
  exact (congrArg (fun m : Memory => m.read8 q) mem).trans (h.view.ram q (visible q seen)).symm

end Discv5.OnWhoareyou.RISCV64
