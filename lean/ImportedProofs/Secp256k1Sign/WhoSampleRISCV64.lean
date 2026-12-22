import ImportedProofs.Secp256k1Sign.WhoDrewRISCV64
import ImportedProofs.Secp256k1Sign.WhoLateDrawRISCV64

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

open Discv5.Reseed.RISCV64 (saveLocations)

variable {a b : DrawSpace} {link : Hash.RISCV64.LinkedImage}

variable {site : Sample} {off : BitVec 64}

def SampleRun (site : Sample) (p : Placement) (a : DrawSpace) (link : Hash.RISCV64.LinkedImage) (i : Input)
    (u : CPU) (m n : RegisterMachine) (events : List Access) : Prop :=
  ExactRun (translation p a.seen a.owned) a.ordinary a.copy link u m
    (List.replicate (ticks link u) none) events n ∧
  Scheduled (translation p a.seen a.owned) a.ordinary m
    (List.replicate (ticks link u) none) n ∧
  site.Effect i (held i) (wholeFrame (entered link u)) (ramView p m) (ramView p n) ∧
  Generator (ramView p n) i.layout i.send (site.next i) ∧ NativeABI m n ∧
  n.regs.get? .x3 = m.regs.get? .x3 ∧ n.regs.get? .x4 = m.regs.get? .x4

theorem SampleCall.run (h : SampleCall l s i j site off u) (valid : i.layout.Valid i.send)
    (start : Generator (ramView p m) i.layout i.send (site.before i))
    (g : DrawGrant p a link i u m) : ∃ n events, SampleRun site p a link i u m n events := by
  have initial := start
  have key := (SendMessage.Layout.seed_regions valid).1
  have cursor := SendMessage.Layout.cursor_inside valid
  obtain ⟨n,events,path,steps,eff,abi⟩ :=
    invoke_draw (site := site) initial h.source h.dest h.len
      (fun x => g.visible _ (.inl (key.2 _ (caller_region_contains_offset _ key.1 x.val x.isLt))))
      (fun x hx => g.visible _ (.inl (cursor.2 _ (caller_region_contains_offset _ cursor.1 x hx)))) g.entry
  have effect : site.Effect i (held i) (wholeFrame (entered link u)) (ramView p m) (ramView p n) :=
    ⟨eff.cursor,eff.bytes,fun z seen => eff.frame z (g.visible z seen)⟩
  exact ⟨n,events,path,steps,effect,effect.generator valid g.stack initial,abi⟩

theorem SampleCall.pair (x : SampleCall l s i j site off u) (y : SampleCall l t k j site off v)
    (pub : SearchPublic i k) (pc : s.pc = t.pc) (sp : frameSP s = frameSP t)
    (va : i.layout.Valid i.send) (vb : k.layout.Valid k.send)
    (left : Generator (ramView p m) i.layout i.send (site.before i))
    (right : Generator (ramView q n) k.layout k.send (site.before k))
    (ga : DrawGrant p a link i u m) (gb : DrawGrant q b link k v n) :
    ∃ r z events, SampleRun site p a link i u m r events ∧ SampleRun site q b link k v n z events ∧
      ticks link u = ticks link v := by
  obtain ⟨r,xs,one⟩ := x.run va left ga
  obtain ⟨z,ys,two⟩ := y.run vb right gb
  have stack : u.reg 2 = v.reg 2 := by rw [x.stack,y.stack,sp]
  have back : u.reg 1 = v.reg 1 := by rw [x.back,y.back,pc]
  obtain ⟨same,time⟩ := draw_trace (site := site) pub x.source y.source x.dest y.dest
    x.len y.len stack back one.1 two.1
  exact ⟨r,z,xs,one,same.symm ▸ two,time⟩

theorem SampleCall.after (h : SampleCall l s i j site off u) (start : RegistersAgree m u)
    (stop : RegistersAgree n v) (abi : NativeABI m n) :
    Sending s i j v ∧ v.pc = s.pc + off := by
  obtain ⟨pc,sp,keep⟩ := abi
  have stable (r : Reg) (b : Nat) (hr : (r,b) ∈ saveLocations) (nz : r ≠ 0) :
      v.reg r = u.reg r :=
    Option.some.inj ((stop.gprs r).symm.trans ((keep (r,b) hr nz).trans (start.gprs r)))
  refine ⟨⟨?_,(stable 9 16 (by decide) (by decide)).trans h.slot,
    (stable 18 24 (by decide) (by decide)).trans h.state,
    (stable 26 88 (by decide) (by decide)).trans h.work,
    (stable 19 32 (by decide) (by decide)).trans h.header,
    (stable 20 40 (by decide) (by decide)).trans h.chosen⟩,?_⟩
  · exact (Option.some.inj ((stop.gprs 2).symm.trans (sp.trans (start.gprs 2)))).trans h.stack
  · exact (Option.some.inj (stop.pc.symm.trans (pc.trans (start.gprs 1)))).trans h.back

end Discv5.OnWhoareyou.RISCV64
