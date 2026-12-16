import ImportedProofs.Discv5SendMessage.ARM64Mutate
import ImportedProofs.Discv5SendMessage.RandomArea

namespace Discv5.SendMessage.ARM64
open Arm64
open Discv5.Baseline
open Discv5.Random.ARM64

set_option maxRecDepth 18000
set_option maxHeartbeats 2200000

variable {l : Layout} {i : Input} {s : State}

theorem invoke_draw {base sha copy calls} {code : Address → Prop} {site : DrawSite} {start : Word}
    (v : l.Valid i) (arch : l.isa = .arm64)
    (generator : Generator s.mem l i start)
    (state : s.readReg64 .x0 = l.state) (ptr : s.sp = l.childSP)
    (dest : callerOutputRegion s = site.region l)
    (entry : Entry base sha copy calls s) :
    ∃ t events, Completed base sha copy calls s t events ∧
      DrawEffect l i code s.mem t.mem site start ∧ (t.pc = s.readReg64 .lr ∧ Crypto.ARM64.Imported.ModeledCPUABI s t ∧ t.status = .Running) := by
  have fits : 608 ≤ l.frame.depth := by simp [Layout.frame,PacketEncode.Frame.depth,arch]
  have term := ARM64.discv5_random.equal.termination
  simp only [Random.ARM64.requirements] at term
  obtain ⟨t,events,run,live,link⟩ := term.1 _ _ _ _ _ entry
  have pair := random_result generator state entry run
  rw [dest] at pair
  have keep := (ARM64.discv5_random.equal.memorySafety _ _ _ _ _ _ _ entry run).1
  have pos : callerCounterRegion s = l.cursor := by
    unfold callerCounterRegion
    rw [state]
    rfl
  have sub : Within (callerStackRegion s) l.frame.stack := by
    unfold callerStackRegion
    rw [ptr]
    exact draw_stack v fits
  refine ⟨t,events,run,draw_effect v generator pair.2 pair.1 ?_,⟨link,(ARM64.discv5_random.equal.abi _ _ _ _ _ _ _ entry run).2,live⟩⟩
  intro q h away
  have outside : ¬(callerStackRegion s).Contains q := fun b => away (.inl (sub.2 q b))
  have count : ¬(callerCounterRegion s).Contains q := by rw [pos]; exact fun b => away (.inr (.inl b))
  have buffer : ¬(callerOutputRegion s).Contains q := by rw [dest]; exact fun b => away (.inr (.inr b))
  exact Crypto.ARM64.Imported.read8_of_cell q (keep q outside count buffer)

end Discv5.SendMessage.ARM64
