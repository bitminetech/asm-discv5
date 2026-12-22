import ImportedProofs.Secp256k1Sign.WhoFlagKeepRISCV64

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


open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState)
open Discv5.RecordChange.RISCV64 (projection)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

variable {layout : TranslatedMemory} {ordinary : Addr → Prop} {r : Runtime layout ordinary}
    {tr : List Access}

theorem SampleCall.finish (h : SampleCall r.link r.initial i j site off u)
    (live : Running r m u) (kept : Intact r.initial i u)
    (free : ∀ b < 104, ¬held i (frameSP r.initial + BitVec.ofNat 64 b))
    (space : RandomSpace r a) (g : DrawMapping layout p a)
    (grant : DrawGrant p a link i u m) (run : SampleRun site p a link i u m n tr) :
    let v := projection layout n u
    Running r n v ∧ Intact r.initial i v ∧ Sending r.initial i j v ∧ v.pc = r.initial.pc + off := by
  have next := live.resume_random space grant.entry run.1 run.2.1 run.2.2.2.2.2.1 run.2.2.2.2.2.2
  have saved := (_root_.RISCV64.discv5_random.equal.memorySafety _ _ _ _ _ _ _ _ _ grant.entry run.1).2
  have reg := entry_registers link u
  have root : (entered link u).reg 9 = i.layout.state := reg.2.1.trans h.source
  have toBuf : (entered link u).reg 18 = (site.region i).base := reg.2.2.1.trans h.dest
  have bytes : remaining (entered link u) = site.size := by
    unfold remaining
    rw [show (entered link u).reg 19#5 = u.reg 12 from reg.2.2.2.1,h.len]
  have dest : outputRegion (entered link u) = site.region i := by
    unfold outputRegion
    rw [toBuf,bytes]
    rfl
  have pos : counterRegion (entered link u) = i.layout.cursor := by
    unfold counterRegion
    rw [root]
    rfl
  have stack : (entered link u).reg 2 = frameSP r.initial - 208 :=
    reg.1.trans (congrArg (· - 208) h.stack)
  refine ⟨next,⟨kept.valid,kept.queue.trans ⟨kept.valid.actions.1,?_⟩,?_⟩,
    h.after live.mapped.regs next.mapped.regs run.2.2.2.2.1⟩
  · intro q hit
    by_cases visible : a.seen q
    · have away := site.outside kept.valid grant.stack hit
      exact ((g.view (s := u) next.mapped.regs).ram q visible).symm.trans
        ((saved q visible (fun b => away (.inl b))
          (by rw [pos];exact fun b => away (.inr (.inl b)))
          (by rw [dest];exact fun b => away (.inr (.inr b)))).trans
            (grant.entry.entry.view.ram q visible))
    · have ram : RAMFrame a.owned m n := run.1.native.physical (fun _ hit => hit) (by intro peer mem; simp at mem)
      exact project_unchanged live.mapped ram q (fun obs owned => visible (g.aliases q obs owned))
  · rintro q ⟨b,hb,loc⟩
    apply Eq.trans _ (kept.saved q ⟨b,hb,loc⟩)
    by_cases visible : a.seen q
    · obtain ⟨cursor,_,buf⟩ := outside_held kept.valid (show ¬held i q from loc.symm ▸ free b hb)
      apply ((g.view (s := u) next.mapped.regs).ram q visible).symm.trans
      apply Eq.trans _ (grant.entry.entry.view.ram q visible)
      apply saved q visible
      · rw [wholeFrame,stack,BitVec.sub_sub,loc]
        exact below_saved (frameSP r.initial) 688 b (by omega)
      · rw [pos];exact cursor
      · rw [dest];exact buf site
    · have ram : RAMFrame a.owned m n := run.1.native.physical (fun _ hit => hit) (by intro peer mem; simp at mem)
      exact project_unchanged live.mapped ram q (fun obs owned => visible (g.aliases q obs owned))

end Discv5.OnWhoareyou.RISCV64
