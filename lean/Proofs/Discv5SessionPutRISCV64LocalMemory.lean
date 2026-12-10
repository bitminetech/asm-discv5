import Proofs.Discv5SessionPutRISCV64LocalAction
import Proofs.RISCV64LinuxRAMData

namespace Discv5.SessionPut.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view patchWord)
open Discv5.StoreBE.RISCV64 (patchRAM)
open Discv5.SessionFind.RISCV64 (mappedBytes_equal)

private theorem ordinary_vmem_load {p : Placement} {initial s : Machine} {base origin : Address}
    (entry : Entry p initial base) (frame : ObserveFrame p initial s)
    (src : regidx) (imm : BitVec 12) (width : Nat)
    (known : (rX_bits src).run s = .ok origin s)
    (span : SpanOf (Readable p initial) (origin + imm.signExtend 64) width)
    (size : width = 1 ∨ width = 8)
    (aligned : width = 8 → (origin + imm.signExtend 64).toNat % 8 = 0) :
    (vmem_read src (imm.signExtend 64) width (.Load .Data) false false false).run s =
      .ok (.Ok (mappedBytes (view p s) (origin + imm.signExtend 64) width)) s := by
  let addr := origin + imm.signExtend 64
  obtain ⟨status, mode, reg, mprv, translation⟩ := entry.platform.dataProfile s frame.1
  have user := (frame.1.1.registers .cur_privilege rfl).trans entry.platform.user
  have first : Readable p initial addr := by
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using span 0 (by omega)
  apply load_address src known (entry.platform.address s frame.1 addr first)
  rcases size with rfl | rfl
  · exact byte_vmem_from_RAM status mode reg mprv user translation
      (entry.platform.bytesRAM s frame.1 addr first).ordinary
  · exact Discv5.IPLAN.RISCV64.word_vmem_from_RAM status mode reg mprv user translation
      (entry.platform.wordRAM s frame.1 addr span (aligned rfl)).ordinary (aligned rfl)

private theorem load_after_read {s : Machine} {raw : BitVec (8 * width)} (imm : BitVec 12)
    (src dst : regidx) (unsigned : Bool) (size : width = 1 ∨ width = 8)
    (read : (vmem_read src (imm.signExtend 64) width (.Load .Data) false false false).run s =
      .ok (.Ok raw) s) :
    (execute_LOAD imm src dst unsigned width).run s =
      ((wX_bits dst (extend_value unsigned raw)) >>= fun _ => (pure RETIRE_SUCCESS : SailM ExecutionResult)).run s := by
  have check : (LeanRV64D.assert (width ≤b Functions.xlen_bytes)
    "extensions/I/base_insts.sail:289.28-289.29").run s = .ok () s := by
    rcases size with rfl | rfl <;> rfl
  simp only [execute_LOAD, run_bind, show sign_extend (m := 64) imm = imm.signExtend 64 from rfl]
  erw [check]
  dsimp only
  erw [read]
  simp only [run_bind]

theorem load_from_pointer {p : Placement} {initial s t : Machine} {base origin : Address}
    (entry : Entry p initial base) (frame : ObserveFrame p initial s)
    (src : regidx) (dst : BitVec 5) (imm : BitVec 12) (unsigned : Bool) (width : Nat)
    (known : (rX_bits src).run s = .ok origin s)
    (span : SpanOf (Readable p initial) (origin + imm.signExtend 64) width)
    (size : width = 1 ∨ width = 8)
    (aligned : width = 8 → (origin + imm.signExtend 64).toNat % 8 = 0)
    (allowed : gprWriteAllowed dst = true)
    (run : (execute_LOAD imm src (.Regidx dst) unsigned width).run s = .ok (.Retire_Success ()) t) :
    ObserveFrame p initial t ∧ ∀ phys value, Peer p initial base phys →
      (execute_LOAD imm src (.Regidx dst) unsigned width).run (patchRAM s phys value) =
        .ok (.Retire_Success ()) (patchRAM t phys value) := by
  let addr := origin + imm.signExtend 64
  let data := mappedBytes (view p s) addr width
  have read := ordinary_vmem_load entry frame src imm width known span size aligned
  have reduced := load_after_read imm src (.Regidx dst) unsigned size read
  rw [reduced] at run
  have writes := local_bind (local_write_x (p := p) (initial := initial) (base := base) dst
    (extend_value unsigned data) allowed) (fun _ => local_pure RETIRE_SUCCESS)
  obtain ⟨final, paired⟩ := writes s (.Retire_Success ()) t frame run
  refine ⟨final, ?_⟩
  intro phys value peer
  have patchEntry := patch_entry entry peer value
  have patchFrame := frame.patch_peer entry peer value
  have known' := patch_execution (commuting_read_x _) known phys value
  have span' : SpanOf (Readable p (patchRAM initial phys value)) addr width :=
    fun i hi => (patch_readable entry peer value _).symm ▸ span i hi
  have data' : mappedBytes (view p (patchRAM s phys value)) addr width = data :=
    mappedBytes_equal _ _ _ _ (fun i hi => patch_byte value (peer.read _ (span i hi)))
  have patchedRead := ordinary_vmem_load patchEntry patchFrame src imm width known' span' size aligned
  change (vmem_read src (imm.signExtend 64) width (.Load .Data) false false false).run (patchRAM s phys value) =
    .ok (.Ok (mappedBytes (view p (patchRAM s phys value)) addr width)) (patchRAM s phys value) at patchedRead
  rw [data'] at patchedRead
  rw [load_after_read imm src (.Regidx dst) unsigned size patchedRead]
  exact paired phys value peer

private theorem unresolved_address {s u : Machine} {src : regidx} {err : Sail.Error exception}
    (off : Address) (kind : MemoryAccessType mem_payload) (width : Nat)
    (bad : (rX_bits src).run s = .error err u) :
    (get_transformed_data_addr src off kind width).run s = .error err u := by
  simp only [get_transformed_data_addr, ext_data_get_addr, run_bind, bad]

theorem load_pointer {s t : Machine} (imm : BitVec 12) (src dst : regidx)
    (unsigned : Bool) (width : Nat) (size : width = 1 ∨ width = 8)
    (run : (execute_LOAD imm src dst unsigned width).run s = .ok (.Retire_Success ()) t) :
    ∃ origin, (rX_bits src).run s = .ok origin s := by
  cases source : (rX_bits src).run s with
  | ok origin u =>
    obtain rfl := pure_read_x src s origin u source
    exact ⟨origin, rfl⟩
  | error err u =>
    have missing := unresolved_address (imm.signExtend 64) (.Load .Data) width source
    have stopped : (vmem_read src (imm.signExtend 64) width (.Load .Data) false false false).run s =
        .error err u := by
      simp only [EStateM.run] at missing
      simp [vmem_read, SailME.run, PreSail.PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind,
        ExceptT.lift, liftM, MonadLiftT.monadLift, MonadLift.monadLift,
        Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind, missing]
    have check : (LeanRV64D.assert (width ≤b Functions.xlen_bytes)
        "extensions/I/base_insts.sail:289.28-289.29").run s = .ok () s := by
      rcases size with rfl | rfl <;> rfl
    simp only [execute_LOAD, run_bind, show sign_extend (m := 64) imm = imm.signExtend 64 from rfl] at run
    erw [check] at run
    dsimp only at run
    erw [stopped] at run
    cases run

theorem store_pointers {s t : Machine} (imm : BitVec 12) (src dst : regidx)
    (run : (execute_STORE imm src dst 8).run s = .ok (.Retire_Success ()) t) :
    (∃ data, (rX_bits src).run s = .ok data s) ∧ (∃ origin, (rX_bits dst).run s = .ok origin s) := by
  have check : (LeanRV64D.assert ((8 : Nat) ≤b Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29").run s = .ok () s := rfl
  simp only [execute_STORE, run_bind, show sign_extend (m := 64) imm = imm.signExtend 64 from rfl] at run
  erw [check] at run
  dsimp only at run
  cases source : (rX_bits src).run s with
  | error err u =>
    erw [source] at run
    cases run
  | ok word u =>
    have same := pure_read_x src s word u source
    subst u
    refine ⟨⟨word, rfl⟩, ?_⟩
    erw [source] at run
    dsimp only at run
    cases dest : (rX_bits dst).run s with
    | ok origin u =>
      obtain rfl := pure_read_x dst s origin u dest
      exact ⟨origin, rfl⟩
    | error err u =>
      have missing := unresolved_address (imm.signExtend 64) (.Store .Data) 8 dest
      have stopped (value : BitVec 64) :
          (vmem_write dst (imm.signExtend 64) 8 value (.Store .Data) false false false).run s = .error err u := by
        simp only [EStateM.run] at missing
        simp [vmem_write, SailME.run, PreSail.PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind,
          ExceptT.lift, liftM, MonadLiftT.monadLift, MonadLift.monadLift,
          Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind, missing]
      simp only [run_pure] at run
      erw [stopped] at run
      cases run

theorem store_from_pointers {p : Placement} {initial s t : Machine} {base origin word : Address}
    (entry : Entry p initial base) (frame : ObserveFrame p initial s)
    (src dst : regidx) (imm : BitVec 12)
    (known : (rX_bits dst).run s = .ok origin s)
    (data : (rX_bits src).run s = .ok word s)
    (span : SpanOf (Writable p initial) (origin + imm.signExtend 64) 8)
    (aligned : (origin + imm.signExtend 64).toNat % 8 = 0)
    (run : (execute_STORE imm src dst 8).run s = .ok (.Retire_Success ()) t) :
    ObserveFrame p initial t ∧ ∀ phys value, Peer p initial base phys →
      (execute_STORE imm src dst 8).run (patchRAM s phys value) =
        .ok (.Retire_Success ()) (patchRAM t phys value) := by
  have original := store_word dst src imm
    (entry.platform.writeWord _ frame.1 _ span aligned) aligned known rfl data
  change (execute_STORE imm src dst 8).run s = _ at original
  rw [original] at run
  cases run
  exact ⟨frame.patch entry span aligned, fun phys value peer =>
    patch_store_word entry frame peer value src dst imm known span aligned data⟩

end Discv5.SessionPut.RISCV64
