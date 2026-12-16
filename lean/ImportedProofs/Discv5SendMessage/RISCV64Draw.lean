import ImportedProofs.Discv5SendMessage.RISCV64Serial
import ImportedProofs.Discv5SendMessage.RISCV64Mutate
import ImportedProofs.Discv5SendMessage.RandomArea
import ImportedProofs.Discv5PacketEncode.RISCV64CipherReplay

namespace Discv5.SendMessage.RISCV64
open LeanRV64D LeanRV64D.Functions
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.Baseline
open Discv5.Random.RISCV64

set_option maxRecDepth 18000
set_option maxHeartbeats 2200000

variable {l : Layout} {i : Input} {p : Placement} {s : Machine}

open Crypto.RISCV64 (CPU)
open Discv5.PacketEncode.RISCV64 (translation read_word)
open Discv5.Reseed.RISCV64 (VirtualState)

open Discv5.Reseed.RISCV64 (NativeABI)

theorem fixed_physical {layout : Reseed.RISCV64.TranslatedMemory} {t : Machine} {a b : CPU}
    (before : VirtualState layout s a) (after : VirtualState layout t b)
    (fixed : FixedPointers a b) :
    t.regs.get? .x3 = s.regs.get? .x3 ∧ t.regs.get? .x4 = s.regs.get? .x4 := by
  constructor
  · have pre : s.regs.get? .x3 = some (a.reg 3) := by
      simpa only [Option.map_id] using (show (s.regs.get? .x3).map id = _ from before.regs.gprs 3)
    have post : t.regs.get? .x3 = some (b.reg 3) := by
      simpa only [Option.map_id] using (show (t.regs.get? .x3).map id = _ from after.regs.gprs 3)
    exact (post.trans (congrArg some fixed.1)).trans pre.symm
  · have pre : s.regs.get? .x4 = some (a.reg 4) := by
      simpa only [Option.map_id] using (show (s.regs.get? .x4).map id = _ from before.regs.gprs 4)
    have post : t.regs.get? .x4 = some (b.reg 4) := by
      simpa only [Option.map_id] using (show (t.regs.get? .x4).map id = _ from after.regs.gprs 4)
    exact (post.trans (congrArg some fixed.2)).trans pre.symm

theorem invoke_draw {cpu : CPU} {linked ordinary layout owned} {code : Address → Prop} {site : DrawSite} {start : Word}
    (v : l.Valid i) (arch : l.isa = .riscv64)
    (generator : Generator (ramView p s) l i start)
    (state : cpu.reg 10 = l.state) (ptr : cpu.reg 2 = l.childSP)
    (dst : cpu.reg 11 = (site.region l).base) (len : (cpu.reg 12).toNat = site.size)
    (entry : Boundary (translation p (SendMessage.scope l code).protected owned) ordinary layout linked cpu s) :
    ∃ t events, ExactRun (translation p (SendMessage.scope l code).protected owned) ordinary layout linked cpu s
      (List.replicate (ticks linked cpu) none) events t ∧
      Scheduled (translation p (SendMessage.scope l code).protected owned) ordinary s
        (List.replicate (ticks linked cpu) none) t ∧
      DrawEffect l i code (ramView p s) (ramView p t) site start ∧ NativeABI s t ∧
      t.regs.get? .x3 = s.regs.get? .x3 ∧ t.regs.get? .x4 = s.regs.get? .x4 := by
  have fits : 688 ≤ l.frame.depth := by simp [Layout.frame,PacketEncode.Frame.depth,arch]
  obtain ⟨t,out,events,path,spec,projection,_,_,_,stages,fixed⟩ :=
    run_wrapper_fixed entry.entry (List.replicate (ticks linked cpu) none) (List.length_replicate ..)
  have run : ExactRun (translation p (SendMessage.scope l code).protected owned) ordinary layout linked cpu s
      (List.replicate (ticks linked cpu) none) events t := ⟨path,out,spec,projection⟩
  have canSeed (k : Fin 32) : (SendMessage.scope l code).protected (l.seed.base+BitVec.ofNat 64 k.val) :=
    writes_state l code _ ((Layout.seed_regions v).1.2 _
      (Crypto.ARM64.Imported.caller_region_contains_offset _ (Layout.seed_regions v).1.1 k.val k.isLt))
  have canCount (k) (hk : k < 8) : (SendMessage.scope l code).protected (l.cursor.base+BitVec.ofNat 64 k) :=
    writes_state l code _ ((Layout.cursor_inside v).2 _
      (Crypto.ARM64.Imported.caller_region_contains_offset _ (Layout.cursor_inside v).1 k hk))
  have pair := random_result generator state canSeed canCount entry.entry.view entry run
  rw [dst,len] at pair
  have keep := (RISCV64.discv5_random.equal.memorySafety _ _ _ _ _ _ _ _ _ entry run).2
  have sp0 : (entered linked cpu).reg 2 = Reseed.RISCV64.frame cpu := (entry_registers linked cpu).1
  have root : (entered linked cpu).reg 9 = l.state := (entry_registers linked cpu).2.1.trans state
  have toBuf : (entered linked cpu).reg 18 = (site.region l).base :=
    (entry_registers linked cpu).2.2.1.trans dst
  have bytes : remaining (entered linked cpu) = site.size := by
    unfold remaining
    rw [show (entered linked cpu).reg 19#5 = cpu.reg 12 from (entry_registers linked cpu).2.2.2.1,len]
  have dest : outputRegion (entered linked cpu) = site.region l := by
    unfold outputRegion
    rw [toBuf,bytes]
    rfl
  have pos : counterRegion (entered linked cpu) = l.cursor := by
    unfold counterRegion
    rw [root]
    rfl
  have sub : Within (wholeFrame (entered linked cpu)) l.frame.stack := by
    unfold wholeFrame
    rw [sp0,Reseed.RISCV64.frame,ptr,BitVec.sub_sub]
    exact draw_stack v fits
  refine ⟨t,events,run,scheduled_steps stages,draw_effect v generator pair.2 pair.1 ?_,RISCV64.discv5_random.equal.abi _ _ _ _ _ _ _ _ _ entry run,
    fixed_physical entry.entry.view projection fixed⟩
  intro q h away
  have outside : ¬(wholeFrame (entered linked cpu)).Contains q := fun b => away (.inl (sub.2 q b))
  have count : ¬(counterRegion (entered linked cpu)).Contains q := by rw [pos]; exact fun b => away (.inr (.inl b))
  have buffer : ¬(outputRegion (entered linked cpu)).Contains q := by rw [dest]; exact fun b => away (.inr (.inr b))
  exact keep q h outside count buffer

end Discv5.SendMessage.RISCV64
