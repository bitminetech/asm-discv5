import ImportedProofs.Secp256k1Sign.WhoGeneratedRISCV64
import ImportedProofs.Secp256k1Sign.WhoEntropy

namespace Discv5.OnWhoareyou.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Random.RISCV64
open Discv5.SendMessage (Generator Within)
open Discv5.SendMessage.RISCV64 (Scheduled)
open Discv5.Reseed.RISCV64 (NativeABI)
open Discv5.PacketEncode.RISCV64 (translation ramView)
open Discv5.Bucket.RISCV64 (Placement)
open Crypto.ARM64.Imported (caller_region_contains_offset)

set_option maxRecDepth 30000
set_option maxHeartbeats 1700000

variable {s t u v : CPU} {i k : Input} {j : Nat} {l : LinkLayout}
  {p q : Placement} {m n : RegisterMachine}

structure DrawSpace where
  seen : Addr → Prop
  owned : Addr → Prop
  ordinary : Addr → Prop
  copy : Copy.RISCV64.Placement

variable {a b : DrawSpace} {link : Hash.RISCV64.LinkedImage}

def Drew (p : Placement) (a : DrawSpace) (link : Hash.RISCV64.LinkedImage) (i : Input)
    (u : CPU) (m n : RegisterMachine) (events : List Access) : Prop :=
  ExactRun (translation p a.seen a.owned) a.ordinary a.copy link u m
    (List.replicate (ticks link u) none) events n ∧
  Scheduled (translation p a.seen a.owned) a.ordinary m
    (List.replicate (ticks link u) none) n ∧
  Sample.key.Effect i (held i) (wholeFrame (entered link u)) (ramView p m) (ramView p n) ∧
  Generator (ramView p n) i.layout i.send (afterKey i) ∧ NativeABI m n ∧
  n.regs.get? .x3 = m.regs.get? .x3 ∧ n.regs.get? .x4 = m.regs.get? .x4

structure DrawGrant (p : Placement) (a : DrawSpace) (link : Hash.RISCV64.LinkedImage) (i : Input)
    (u : CPU) (m : RegisterMachine) : Prop where
  visible : ∀ z, held i z → a.seen z
  stack : Within (wholeFrame (entered link u)) i.layout.stack
  entry : Boundary (translation p a.seen a.owned) a.ordinary a.copy link u m

theorem DrawKey.run (h : DrawKey l s i j u) (valid : i.layout.Valid i.send) (input : i.Valid)
    (start : ∀ z, held i z → (ramView p m).read8 z = i.mem.read8 z)
    (g : DrawGrant p a link i u m) : ∃ n events, Drew p a link i u m n events := by
  have initial := entropy_start valid input start
  have key := (SendMessage.Layout.seed_regions valid).1
  have cursor := SendMessage.Layout.cursor_inside valid
  obtain ⟨n,events,path,steps,eff,abi⟩ :=
    invoke_draw (site := .key) initial h.source h.dest h.len
      (fun x => g.visible _ (.inl (key.2 _ (caller_region_contains_offset _ key.1 x.val x.isLt))))
      (fun x hx => g.visible _ (.inl (cursor.2 _ (caller_region_contains_offset _ cursor.1 x hx)))) g.entry
  have effect : Sample.key.Effect i (held i) (wholeFrame (entered link u)) (ramView p m) (ramView p n) :=
    ⟨eff.cursor,eff.bytes,fun z seen => eff.frame z (g.visible z seen)⟩
  exact ⟨n,events,path,steps,effect,effect.generator valid g.stack initial,abi⟩

theorem DrawKey.pair (x : DrawKey l s i j u) (y : DrawKey l t k j v)
    (pub : SearchPublic i k) (pc : s.pc = t.pc) (sp : frameSP s = frameSP t)
    (va : i.layout.Valid i.send) (vb : k.layout.Valid k.send) (ia : i.Valid) (ib : k.Valid)
    (left : ∀ z, held i z → (ramView p m).read8 z = i.mem.read8 z)
    (right : ∀ z, held k z → (ramView q n).read8 z = k.mem.read8 z)
    (ga : DrawGrant p a link i u m) (gb : DrawGrant q b link k v n) :
    ∃ r z events, Drew p a link i u m r events ∧ Drew q b link k v n z events ∧
      ticks link u = ticks link v := by
  obtain ⟨r,xs,one⟩ := x.run va ia left ga
  obtain ⟨z,ys,two⟩ := y.run vb ib right gb
  have stack : u.reg 2 = v.reg 2 := by rw [x.stack,y.stack,sp]
  have back : u.reg 1 = v.reg 1 := by rw [x.back,y.back,pc]
  obtain ⟨same,time⟩ := draw_trace (site := .key) pub x.source y.source x.dest y.dest
    x.len y.len stack back one.1 two.1
  exact ⟨r,z,xs,one,same.symm ▸ two,time⟩

end Discv5.OnWhoareyou.RISCV64
