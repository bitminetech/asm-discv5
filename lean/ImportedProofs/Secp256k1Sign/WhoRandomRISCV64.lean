import ImportedProofs.Secp256k1Sign.WhoRandom
import ImportedProofs.Discv5SendMessage.RISCV64Draw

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

theorem invoke_draw {cpu : CPU} {linked ordinary layout owned} {held : Address → Prop} {site : Sample}
    (generator : Generator (ramView p s) i.layout i.send (site.before i))
    (state : cpu.reg 10 = i.layout.state)
    (dst : cpu.reg 11 = (site.region i).base) (len : (cpu.reg 12).toNat = site.size)
    (canSeed : ∀ k : Fin 32, held (i.layout.seed.base + BitVec.ofNat 64 k.val))
    (canCount : ∀ k < 8, held (i.layout.cursor.base + BitVec.ofNat 64 k))
    (entry : Boundary (translation p held owned) ordinary layout linked cpu s) :
    ∃ t events, ExactRun (translation p held owned) ordinary layout linked cpu s
      (List.replicate (ticks linked cpu) none) events t ∧
      Scheduled (translation p held owned) ordinary s
        (List.replicate (ticks linked cpu) none) t ∧
      site.Effect i held (wholeFrame (entered linked cpu)) (ramView p s) (ramView p t) ∧ NativeABI s t ∧
      t.regs.get? .x3 = s.regs.get? .x3 ∧ t.regs.get? .x4 = s.regs.get? .x4 := by
  obtain ⟨t,out,events,path,spec,projection,_,_,_,stages,fixed⟩ :=
    run_wrapper_fixed entry.entry (List.replicate (ticks linked cpu) none) (List.length_replicate ..)
  have run : ExactRun (translation p held owned) ordinary layout linked cpu s
      (List.replicate (ticks linked cpu) none) events t := ⟨path,out,spec,projection⟩
  have pair := SendMessage.RISCV64.random_result generator state canSeed canCount entry.entry.view entry run
  rw [dst,len] at pair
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
  refine ⟨t,events,run,scheduled_steps stages,⟨pair.1,pair.2,?_⟩,RISCV64.discv5_random.equal.abi _ _ _ _ _ _ _ _ _ entry run,
    SendMessage.RISCV64.fixed_physical entry.entry.view projection fixed⟩
  intro q h away
  have outside : ¬(wholeFrame (entered linked cpu)).Contains q := fun b => away (.inl b)
  have count : ¬(counterRegion (entered linked cpu)).Contains q := by rw [pos]; exact fun b => away (.inr (.inl b))
  have buffer : ¬(outputRegion (entered linked cpu)).Contains q := by rw [dest]; exact fun b => away (.inr (.inr b))
  exact keep q h outside count buffer

theorem draw_trace {j : Input} {site : Sample} {a b : CPU}
    {l o r k v w linked m n f g x y h z}
    (pub : SearchPublic i j) (la : a.reg 10 = i.layout.state) (rb : b.reg 10 = j.layout.state)
    (left : a.reg 11 = (site.region i).base) (right : b.reg 11 = (site.region j).base)
    (ls : (a.reg 12).toNat = site.size) (rs : (b.reg 12).toNat = site.size)
    (stack : a.reg 2 = b.reg 2) (back : a.reg 1 = b.reg 1)
    (first : ExactRun l o r linked a m h x f) (second : ExactRun k v w linked b n z y g) :
    x = y ∧ ticks linked a = ticks linked b := by
  have dest := left.trans ((congrArg Crypto.Baseline.Region.base (site.region_eq pub)).trans right.symm)
  have same : SamePublic a b :=
    ⟨stack,la.trans (pub.state.trans rb.symm),dest,BitVec.eq_of_toNat_eq (ls.trans rs.symm),back⟩
  refine ⟨first.native.public second.native same,?_⟩
  rw [ticks,ticks,(same.start (linked := linked)).length]

end Discv5.OnWhoareyou.RISCV64
