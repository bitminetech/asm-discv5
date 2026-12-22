import ImportedProofs.Secp256k1Sign.WhoRetain
import ImportedProofs.Secp256k1Sign.WhoIdleRISCV64
import ImportedProofs.Secp256k1Sign.WhoSelectedRISCV64

namespace Discv5.OnWhoareyou.RISCV64
open LeanRV64D LeanRV64D.Functions
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.Baseline
open Discv5.SendMessage (Generator)
open Discv5.Random.RISCV64

set_option maxRecDepth 18000
set_option maxHeartbeats 2200000

variable {i : Input} {p : Placement} {s : Machine}

open Crypto.RISCV64 (CPU)
open Discv5.PacketEncode.RISCV64 (translation read_word)
open Discv5.Reseed.RISCV64 (VirtualState)

open Discv5.Reseed.RISCV64 (NativeABI)
open Discv5.SendMessage.RISCV64 (Scheduled scheduled_steps)

theorem draw_actions {cpu : CPU} {linked ordinary layout owned} {held : Address → Prop} {site : Sample}
    (state : cpu.reg 10 = i.layout.state)
    (dst : cpu.reg 11 = (site.region i).base) (len : (cpu.reg 12).toNat = site.size)
    (entry : Boundary (translation p held owned) ordinary layout linked cpu s)
    {t events} (run : ExactRun (translation p held owned) ordinary layout linked cpu s
      (List.replicate (ticks linked cpu) none) events t) (valid : i.layout.Valid i.send)
    (visible : ∀ q, i.layout.actions.Contains q → held q)
    (sub : SendMessage.Within (wholeFrame (entered linked cpu)) i.layout.stack) :
    PacketEncode.SameBytes (ramView p s) (ramView p t) i.layout.actions := by
  have keep := (RISCV64.discv5_random.equal.memorySafety _ _ _ _ _ _ _ _ _ entry run).2
  have root : (entered linked cpu).reg 9 = i.layout.state := (entry_registers linked cpu).2.1.trans state
  have toBuf : (entered linked cpu).reg 18 = (site.region i).base :=
    (entry_registers linked cpu).2.2.1.trans dst
  have bytes : remaining (entered linked cpu) = site.size := by
    unfold remaining
    rw [show (entered linked cpu).reg 19#5 = cpu.reg 12 from (entry_registers linked cpu).2.2.2.1,len]
  have dest : outputRegion (entered linked cpu) = site.region i := by
    unfold outputRegion
    rw [toBuf,bytes]
    rfl
  have pos : counterRegion (entered linked cpu) = i.layout.cursor := by
    unfold counterRegion
    rw [root]
    rfl
  refine ⟨valid.actions.1,?_⟩
  intro q seen
  have away := site.outside valid sub seen
  have h := visible q seen
  have outside : ¬(wholeFrame (entered linked cpu)).Contains q := fun b => away (.inl b)
  have count : ¬(counterRegion (entered linked cpu)).Contains q := by rw [pos]; exact fun b => away (.inr (.inl b))
  have buffer : ¬(outputRegion (entered linked cpu)).Contains q := by rw [dest]; exact fun b => away (.inr (.inr b))
  exact keep q h outside count buffer

end Discv5.OnWhoareyou.RISCV64

namespace Discv5.OnWhoareyou.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Init.RISCV64.KeyCall (CallIn Return fullStack outputArea)
open Discv5.SendMessage (Within)

set_option maxRecDepth 32000
set_option maxHeartbeats 2100000
attribute [local irreducible] keyContext publicKey ephemeral

variable {s : CPU} {i : Input} {j : Nat} {l : LinkLayout}

theorem PointCall.actions {policy} {c : CallIn (target l s.pc .publicKey) policy}
    {env out events} (h : PointCall l s i j c.cpu)
    (r : Return c env (keyContext i) out events)
    (valid : i.layout.Valid i.send) (stack : Within (fullStack c.cpu) i.layout.stack) :
    PacketEncode.SameBytes c.cpu.mem out.1.mem i.layout.actions := by
  have area : outputArea c.cpu = pointArea i := by rw [outputArea,h.output]; rfl
  refine ⟨valid.actions.1,?_⟩
  intro p seen
  have off := point_outside valid seen
  exact Crypto.ARM64.Imported.read8_of_cell p (r.post.frame p (outside_actions valid stack seen)
      (fun hit => off (area ▸ hit)))

end Discv5.OnWhoareyou.RISCV64
