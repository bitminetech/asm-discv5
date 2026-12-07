import Models.Discv5LoadBERISCV64

namespace Discv5.LoadBE.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

theorem image_bytes : sites.flatMap (·.encoding.bytes) = Image.riscv64Bytes := by
  decide +kernel

private theorem run_bind {α β : Type} (a : SailM α) (k : α → SailM β) (m : Machine) :
    ((a >>= k : SailM β).run m) = match a.run m with
    | .ok v m' => (k v).run m'
    | .error e m' => .error e m' := by
  simp only [EStateM.run, Bind.bind, EStateM.bind]
  cases a m <;> rfl

private theorem run_map {α β : Type} (f : α → β) (a : SailM α) (m : Machine) :
    ((f <$> a : SailM β).run m) = match a.run m with
    | .ok v m' => .ok (f v) m'
    | .error e m' => .error e m' := by
  simp only [EStateM.run, Functor.map, EStateM.map]
  cases a m <;> rfl

private theorem run_pure {α : Type} (a : α) (m : Machine) :
    (pure a : SailM α).run m = .ok a m := rfl

private theorem run_read (m : Machine) (r : Register) (v : RegisterType r)
    (h : m.regs.get? r = some v) :
    (LeanRV64D.readReg r).run m = .ok v m := by
  unfold LeanRV64D.readReg PreSail.readReg
  rw [run_bind]
  have hg : (get : SailM Machine).run m = .ok m m := rfl
  rw [hg]
  simp only
  rw [h]
  rfl

private theorem zca_enabled (m : Machine) (profile : DecodeProfile m) :
    (currentlyEnabled .Ext_Zca).run m = .ok true m := by
  have cEnabled : (currentlyEnabled .Ext_C).run m = .ok true m := by
    rw [currentlyEnabled.eq_def]
    have cBit : _get_Misa_C 0x800000000014112d#64 = 1#1 := rfl
    simp [run_map, run_read m .misa _ profile.misa, cBit, hartSupports,
      LeanRV64D.Functions.xlen, LeanRV64D.Functions.not]
  rw [currentlyEnabled.eq_def]
  simp [run_map, cEnabled, hartSupports]

private theorem landing_pads_disabled (m : Machine) (profile : DecodeProfile m) :
    (currentlyEnabled .Ext_Zicfilp).run m = .ok false m := by
  have csr : (currentlyEnabled .Ext_Zicsr).run m = .ok true m := by
    rw [currentlyEnabled.eq_def]
    simp [hartSupports]
  have mlpe : (get_xLPE .Machine).run m = .ok false m := by
    rw [get_xLPE.eq_def]
    simp only [run_bind, run_read m .mseccfg 0 profile.security, run_pure]
    rfl
  rw [currentlyEnabled.eq_def]
  simp [run_map, csr, mlpe, run_read m .cur_privilege .Machine profile.privilege, hartSupports]

private theorem run_decode_register (word : BitVec 5) (m : Machine) :
    (encdec_reg_backwards word).run m =
      .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) m := rfl

private theorem pause_enabled (m : Machine) :
    (currentlyEnabled .Ext_Zihintpause).run m = .ok true m := by
  simp only [currentlyEnabled, hartSupports, run_pure]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
set_option linter.unusedSimpArgs false in
theorem decoded_with_extensions (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) {site : Site}
    (member : site ∈ sites) : site.encoding.decode.run m = .ok site.instr m := by
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [Encoding.decode]
    first | unfold encdec_compressed_backwards | unfold encdec_backwards
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
      compressed, landingPads, pause_enabled, ↓reduceIte]
    try rfl

theorem decoded_at (m : Machine) (profile : DecodeProfile m) {site : Site}
    (member : site ∈ sites) : site.encoding.decode.run m = .ok site.instr m :=
  decoded_with_extensions m (zca_enabled m profile) (landing_pads_disabled m profile) member

theorem scalar_at {site : Site} (member : site ∈ sites) :
    match site.encoding with
    | .base _ => site.instr = site.scalar
    | .compressed _ => expand site.instr = some (.ExecuteAs site.scalar) := by
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem linked_site {site : Site} (member : site ∈ sites) :
    (Image.riscv64Bytes.drop site.offset).take site.encoding.width = site.encoding.bytes := by
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem encoding_at {site : Site} (member : site ∈ sites) :
    encodingAt Image.riscv64Bytes site.offset = some site.encoding := by
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

/-- The pinned Sail decoder reads the linked instruction bytes at the recorded offset and
produces the corresponding instruction and width without changing architectural state. -/
theorem decode_linked (bytes : List (BitVec 8)) (m : Machine) (image : bytes = Image.riscv64Bytes)
    (profile : DecodeProfile m) {site : Site} (member : site ∈ sites) :
    decodeAt bytes site.offset m = some (site.encoding.width, .ok site.instr m) := by
  unfold decodeAt
  rw [image, encoding_at member]
  simp [decoded_at m profile member]

/-- Instruction-specific Sail definitions determine the expansion of the compressed sites. -/
theorem compressed_expansion {site : Site} (member : site ∈ sites)
    (compressed : site.encoding.width = 2) :
    expand site.instr = some (.ExecuteAs site.scalar) := by
  have h := scalar_at member
  cases shape : site.encoding with
  | compressed => simpa [shape] using h
  | base =>
    simp [Encoding.width, shape] at compressed

/-- The byte-load execution step writes the zero-extended byte if the pinned virtual-memory
operation succeeds without changing state. The virtual-to-physical mapping and memory
operation itself are separate obligations. -/
theorem execute_load_byte (m : Machine) (byte : BitVec 8)
    (read : (vmem_read (.Regidx 10) 0#64 1 (.Load .Data) false false false).run m =
      .ok (.Ok byte) m) :
    (execute_LOAD 0 (.Regidx 10) (.Regidx 6) true 1).run m =
      .ok (.Retire_Success ()) { m with regs := m.regs.insert .x6 (byte.zeroExtend 64) } := by
  simp only [execute_LOAD]
  have read' : (vmem_read (.Regidx 10) (sign_extend (m := 64) (0 : BitVec 12))
      1 (.Load .Data) false false false).run m = .ok (.Ok byte) m := read
  have assertion : ((assert (1 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run m = .ok () m := rfl
  simp only [run_bind, assertion, read']
  rfl

end Discv5.LoadBE.RISCV64
