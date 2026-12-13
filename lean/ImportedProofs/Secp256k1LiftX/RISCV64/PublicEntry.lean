import ImportedProofs.Secp256k1LiftX.RISCV64.PublicCalls

namespace Discv5.Imported.Secp256k1LiftX.RISCV64

open Crypto.RISCV64 (CPU Reg Addr Access)
open Crypto.Poly1305.RISCV64 (PublicFlow publicPath)
open Crypto.X25519.Invert.RISCV64
  (Op scalar observations observations_append projectAll public_fragment execute)
open Crypto.P256.ModPow.RISCV64 (run)
open Crypto.P256.PointLoad.RISCV64 (errorStatus reject modulusWordsAt)

theorem fragment_then_fetch {code : List Op} {last : Op} {known : List Reg} {a b : CPU}
    (same : PublicFlow known a b)
    (checked : ((projectAll code).bind fun ops => publicPath ops known).isSome = true)
    (terminal : ∀ s : CPU, last.accesses s = [Access.fetch s.pc last.width]) :
    observations (code ++ [last]) a = observations (code ++ [last]) b := by
  obtain ⟨_, cert⟩ := Option.isSome_iff_exists.mp checked
  have both := public_fragment same cert
  rw [observations_append, observations_append, both.1]
  change _ ++ [last.accesses (execute code a)] = _ ++ [last.accesses (execute code b)]
  rw [terminal, terminal, both.2.pc]

private def tagCheck := scalar (.branch .ltu 6 5 0x274#64) 4
private def tagPreparation := tagCode.take 3

set_option maxHeartbeats 3200000 in
theorem public_frame {a b : CPU} (same : SamePublic a b) : frameTrace a = frameTrace b := by
  have enter : PublicFlow [2] a b := ⟨same.pc, fun r h => by
    have eq : r = 2 := by simpa using h
    subst r
    exact same.stack⟩
  have ea := enter_effect a
  have eb := enter_effect b
  have prep : PublicFlow [0, 10, 11] (run enterCode a) (run enterCode b) := by
    refine ⟨by rw [ea.pc, eb.pc, same.pc], ?_⟩
    intro r h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · rw [Crypto.RISCV64.reg_zero, Crypto.RISCV64.reg_zero]
    · rw [ea.registers 10 (by decide), eb.registers 10 (by decide), same.output]
    · rw [ea.registers 11 (by decide), eb.registers 11 (by decide), same.input]
  have sa : Captured (run enterCode a) (started a) := setup_effect _
  have sb : Captured (run enterCode b) (started b) := setup_effect _
  have args : PublicFlow [18] (started a) (started b) := by
    refine ⟨by rw [sa.pc, sb.pc, ea.pc, eb.pc, same.pc], ?_⟩
    intro r h
    have eq : r = 18 := by simpa using h
    subst r
    rw [sa.input, sb.input, ea.registers 11 (by decide), eb.registers 11 (by decide), same.input]
  have shape : tagCode = tagPreparation ++ [tagCheck] := by decide +kernel
  unfold frameTrace
  rw [fragment_trace enter (by decide +kernel), fragment_trace prep (by decide +kernel)]
  rw [shape, fragment_then_fetch (code := tagPreparation) (last := tagCheck) args (by decide +kernel) (fun _ => rfl)]

theorem tagged_pc_public {a b : CPU} (same : SamePublic a b)
    (ca : EntryResources a) (cb : EntryResources b) : (tagged a).pc = (tagged b).pc := by
  rw [(tag_effect a ca.input_not_saved).pc, (tag_effect b cb.input_not_saved).pc]
  exact congrArg₂ (· + ·) same.pc (congrArg (fun tag => if recognizedTag tag then 0x38#64 else 0x2a8#64) same.tag)

private def coordPrefix := coordinateCode.take (coordinateCode.length - 1)

set_option maxRecDepth 24000 in
theorem public_coordinate {a b : CPU} (same : SamePublic a b)
    (ca : EntryResources a) (cb : EntryResources b) :
    observations coordinateCode (tagged a) = observations coordinateCode (tagged b) := by
  let ta := tag_effect a ca.input_not_saved
  let tb := tag_effect b cb.input_not_saved
  have regs : PublicFlow [18, 27] (tagged a) (tagged b) := by
    refine ⟨tagged_pc_public same ca cb, ?_⟩
    intro r h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · rw [ta.input, tb.input, same.input]
    · rw [ta.modulus, tb.modulus, same.pc]
  have shape : coordinateCode = coordPrefix ++ [Crypto.X25519.Invert.RISCV64.lift (reject 0x102#64)] := by
    decide +kernel
  rw [shape]
  exact fragment_then_fetch regs (by decide +kernel) (fun _ => rfl)

theorem checked_pc_public {a b : CPU} (same : SamePublic a b)
    (ca : EntryResources a) (cb : EntryResources b) (ka : Constants a) (kb : Constants b) :
    (checked a).pc = (checked b).pc := by
  unfold checked
  rw [(coordinate_dispatch (tagged a)).1, (coordinate_dispatch (tagged b)).1, tagged_pc_public same ca cb,
    ca.tagged_x, cb.tagged_x, ca.tagged_modulus, cb.tagged_modulus, ka.modulus, kb.modulus, same.coordinate]

private def returnPrefix := leaveCode.take (leaveCode.length - 1)

theorem public_exit {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2 = t.reg 2) :
    observations leaveCode s = observations leaveCode t := by
  have shape : leaveCode = returnPrefix ++ [scalar .ret 2] := by decide +kernel
  rw [shape]
  apply fragment_then_fetch (known := [2]) ⟨pc, fun r h => ?_⟩ (by decide +kernel) (fun _ => rfl)
  have eq : r = 2 := by simpa using h
  subst r
  exact sp

end Discv5.Imported.Secp256k1LiftX.RISCV64
