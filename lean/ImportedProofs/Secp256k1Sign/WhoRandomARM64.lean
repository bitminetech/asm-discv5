import ImportedProofs.Secp256k1Sign.WhoRandom
import ImportedProofs.Discv5SendMessage.ARM64Draw

namespace Discv5.OnWhoareyou.ARM64
open Arm64
open Discv5.Baseline
open Discv5.SendMessage (Generator)
open Discv5.Random.ARM64

set_option maxRecDepth 18000
set_option maxHeartbeats 2200000

variable {i : Input} {s : State}

theorem invoke_draw {base sha copy calls} {held : Address → Prop} {site : Sample}
    (generator : Generator s.mem i.layout i.send (site.before i))
    (state : s.readReg64 .x0 = i.layout.state)
    (dest : callerOutputRegion s = site.region i)
    (entry : Entry base sha copy calls s) :
    ∃ t events, Completed base sha copy calls s t events ∧
      site.Effect i held (callerStackRegion s) s.mem t.mem ∧ (t.pc = s.readReg64 .lr ∧ Crypto.ARM64.Imported.ModeledCPUABI s t ∧ t.status = .Running) := by
  have term := ARM64.discv5_random.equal.termination
  simp only [Random.ARM64.requirements] at term
  obtain ⟨t,events,run,live,link⟩ := term.1 _ _ _ _ _ entry
  have pair := SendMessage.ARM64.random_result generator state entry run
  rw [dest] at pair
  have keep := (ARM64.discv5_random.equal.memorySafety _ _ _ _ _ _ _ entry run).1
  have pos : callerCounterRegion s = i.layout.cursor := by
    unfold callerCounterRegion
    rw [state]
    rfl
  refine ⟨t,events,run,⟨pair.1,pair.2,?_⟩,⟨link,(ARM64.discv5_random.equal.abi _ _ _ _ _ _ _ entry run).2,live⟩⟩
  intro q h away
  have outside : ¬(callerStackRegion s).Contains q := fun b => away (.inl b)
  have count : ¬(callerCounterRegion s).Contains q := by rw [pos]; exact fun b => away (.inr (.inl b))
  have buffer : ¬(callerOutputRegion s).Contains q := by rw [dest]; exact fun b => away (.inr (.inr b))
  exact Crypto.ARM64.Imported.read8_of_cell q (keep q outside count buffer)

theorem draw_trace {j : Input} {site : Sample} {t u v : State} {base sha copy calls x y}
    (pub : SearchPublic i j) (la : s.readReg64 .x0 = i.layout.state) (rb : t.readReg64 .x0 = j.layout.state)
    (left : callerOutputRegion s = site.region i) (right : callerOutputRegion t = site.region j)
    (stack : s.sp = t.sp) (back : s.readReg64 .lr = t.readReg64 .lr)
    (a : Entry base sha copy calls s) (b : Entry base sha copy calls t)
    (first : Completed base sha copy calls s u x) (second : Completed base sha copy calls t v y) : x = y := by
  have dest := left.trans ((site.region_eq pub).trans right.symm)
  have same : PublicInputs s t :=
    ⟨la.trans (pub.state.trans rb.symm),congrArg Crypto.Baseline.Region.base dest,
      BitVec.eq_of_toNat_eq (congrArg Crypto.Baseline.Region.bytes dest),stack,back⟩
  exact (ARM64.discv5_random.equal.publicTrace _ _ _ _ _ _ _ _ _ _ a b same first second).1

end Discv5.OnWhoareyou.ARM64
