import ImportedProofs.Discv5RLPDecode.Bridge
import ImportedProofs.Discv5RLPDecode.RISCV64Entry
import ImportedProofs.Discv5RLPDecode.RISCV64UserStep
import RlpProofs.RISCV64.ObservationSafety
import RlpProofs.RISCV64.DecodeFrame
import RlpProofs.LayoutTransport

namespace Discv5.RLPDecode.RISCV64User

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 (Addr CPU Access)
open Crypto.RISCV64.SailPort
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (read8_of_cell allPerm_true_iff)
open Discv5.Reseed.RISCV64
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Rlp.Baseline (Placement Event SafeTrace StackAccess)
open Rlp.Layout Rlp.Reference Rlp.RISCV64

set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

private theorem firstFetch (op : Op) (s : CPU) (a : Access) (seen : a ∈ op.accesses s)
    (code : a.isData = false) : a = Access.fetch s.pc op.width := by
  cases op with
  | shiftRight d x y => exact List.mem_singleton.mp seen
  | core poly =>
    cases poly with
    | core chacha =>
      cases chacha with
      | core hmac =>
        cases hmac with
        | scalar i =>
          cases i with
          | mk i width =>
            cases i <;> simp [Op.accesses, Op.width, Crypto.Poly1305.RISCV64.Op.accesses,
              Crypto.Poly1305.RISCV64.Op.width, Crypto.ChaCha20.RISCV64.Op.accesses,
              Crypto.ChaCha20.RISCV64.Op.width, Crypto.HMACSHA256.RISCV64.Op.accesses,
              Crypto.HMACSHA256.RISCV64.Op.width, Crypto.RISCV64.Op.accesses] at seen ⊢
            all_goals
              first
              | exact seen
              | rcases seen with rfl | rfl
                · rfl
                · cases code
        | _ => all_goals exact List.mem_singleton.mp seen
      | _ => all_goals exact List.mem_singleton.mp seen
    | _ => all_goals exact List.mem_singleton.mp seen

private theorem rebuiltEvent {s out : CPU} {p : Placement} {rows : List (CPU × Op)}
    (path : ControlPath .decode p.code.base s rows out)
    (image : LinkedImage p.code.base s)
    (perms : ∀ row ∈ rows, (row.2.accesses row.1).all (Access.permitted row.1.mem) = true)
    (stack : ∀ event ∈ rows.map (fun r => observation r.2 r.1), event.sp = p.stack.base)
    (row : CPU × Op) (member : row ∈ rows) :
    fullEvent p.code.base p.stack.base (stripEvent (observation row.2 row.1)) =
      observation row.2 row.1 := by
  obtain ⟨off, pc, site⟩ := path.sites row member
  obtain ⟨loc⟩ := Routine.site site
  have hit : loc.bytes ∈ Routine.decode.instructions :=
    (congrArg (loc.bytes ∈ ·) loc.partition).mpr (List.mem_append_right _ List.mem_cons_self)
  have pack := Routine.decode.packed _ hit
  have size : 2 ≤ loc.bytes.size := by unfold ChunkPacked at pack; split at pack <;> omega
  have total : byteLength Routine.decode.instructions = off + loc.bytes.size + byteLength loc.after := by
    have pos : off = byteLength loc.before := by simpa using loc.address
    simpa [byteLength, pos, Nat.add_assoc] using congrArg byteLength loc.partition
  have fits : off < byteLength Routine.decode.instructions := by omega
  have relative : (row.1.pc - Routine.decode.address p.code.base).toNat = off := by
    have validOffset : off < 2^64 := by
      have length : byteLength Routine.decode.instructions < 2^64 := by decide
      exact Nat.lt_trans fits length
    rw [pc, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt validOffset]
  have byte (j : Nat) (inside : j < 2) :
      row.1.mem.read8 (row.1.pc + BitVec.ofNat 64 j) =
        ((Routine.decode.instructions.flatMap Array.toList)[off + j]!).toBitVec := by
    have addr : row.1.pc + BitVec.ofNat 64 j =
        Routine.decode.address p.code.base + BitVec.ofNat 64 (off + j) := by
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    have executable : (s.mem.perm (row.1.pc + BitVec.ofNat 64 j)).x = true := by
      rw [addr]
      exact (allPerm_true_iff _ (·.x) _ _).mp (image.executable .decode) (off + j) (by omega)
    rw [read8_of_cell _ (path.executableCells perms row member _ executable), addr]
    exact congrArg UInt8.toBitVec (image.loaded .decode (off + j) (by omega))
  have high := byte 1 (by decide)
  have low : row.1.mem.read8 (row.1.pc + 0#64) =
      ((Routine.decode.instructions.flatMap Array.toList)[off]!).toBitVec := by
    simpa only [Nat.add_zero] using byte 0 (by decide)
  have sp : row.1.reg 2#5 = p.stack.base := stack _ (List.mem_map.mpr ⟨row, member, rfl⟩)
  simp only [fullEvent, stripEvent, observation, relative, fetchFootprint, Arm64.Memory.read16,
    ← high, ← low, sp]
  rfl

theorem rlp_decode_equal {i : Invocation} {p a s} {m : RegisterMachine}
    {layout : TranslatedMemory} {ordinary : Addr → Prop} :
    Callable (i := i) (p := p) (a := a) (s := s) (m := m) (layout := layout) (ordinary := ordinary) := by
  intro ready view platform observed
  obtain ⟨before, exit, body, pc, memory, value, shape⟩ := ready.body
  let rows := decodeBodyRows s i.bytes i.items ++ [(before, exit.resultInstruction),
    (exit.resultInstruction.step before, measureRet)]
  let serial := measureRet.step (exit.resultInstruction.step before)
  let events := rows.map (fun r => observation r.2 r.1)
  have path : ControlPath .decode p.code.base s rows serial := body.append (exit.control before pc)
  have shape' : blockObservations rows =
      decodeBodyTrace p.code.base i.encoded i.items i.offset i.bytes ++ decodeExitTrace p.code.base exit := by
    simpa only [rows, blockObservations, List.map_append] using
      congrArg₂ List.append shape (decode_exit_events before exit pc)
  have grants := ready.grants exit
  rw [← shape'] at grants
  have authorized := authorized_of_event_loans grants.loans
  have data := path.data_grants_from ready.loans ready.place authorized
  have code := path.code_permissions ready.image ready.baseAligned ready.executableOwned
  have perms : ∀ row ∈ rows, (row.2.accesses row.1).all (Access.permitted row.1.mem) = true := by
    intro row hit
    apply List.all_eq_true.mpr
    intro a member
    cases kind : a.isData with
    | false => simpa only [firstFetch row.2 row.1 a member kind] using (code row hit).2.1
    | true => exact (data row hit a member kind).1
  have stack : ∀ event ∈ events, event.sp = p.stack.base :=
    fun event hit => (path.decode_observed_sp event hit).trans ready.stack
  have safe := path.safe_observations ready.place authorized (fun row hit => (code row hit).2.2) ?_
    (decode_history_stripped _ (by simpa only [List.map_map, Function.comp_def, blockObservations] using decode_prior_reads grants))
  · have publicShape : events.map stripEvent = decodePublicEvents p.code.base i.encoded i.items i.offset i.bytes := by
      simpa only [events, List.map_map, Function.comp_def, blockObservations, decodePublicEvents,
        ← decode_exit_unique value] using shape'
    have bound : events.length ≤ 2048 * (1 + i.bytes.size) := by
      simpa [events, rows] using decode_body_bound s i.bytes i.items
    have rebuilt : (events.map stripEvent).map (fullEvent p.code.base p.stack.base) = events := by
      unfold events
      simp only [List.map_map]
      apply List.map_congr_left
      exact rebuiltEvent path ready.image perms stack
    refine ⟨events, (congrArg (List.map (fullEvent p.code.base p.stack.base)) publicShape).symm.trans rebuilt |>.symm,
      bound, safe, stack, ?_⟩
    intro peers ticks
    obtain ⟨final, asts, retired, count, returned, system, frame, effects, idle⟩ :=
      replay_user_path path ready.image (fun row hit => (code row hit).1) perms platform
        (fun _ => rfl) (fun _ _ => rfl) (RAMFrame.refl _ _) view peers
        (by simpa only [events, List.length_map] using ticks)
    obtain ⟨status, retPC, stableMemory, _⟩ := exit.effect before
    have link : before.reg 1#5 = p.returnAddress :=
      (body.decode_saved (by decide)).trans ready.linkRegister
    have destination : serial.pc = p.returnAddress :=
      retPC.trans ((congrArg (fun a : Addr => a &&& ~~~1#64) link).trans (decode_return_mask _ ready.linkAligned))
    have statusCode : (serial.reg 10#5).toNat = exit.status.code := by
      rw [show serial.reg 10#5 = _ from status]
      change exit.status.code % 2^64 = _
      cases exit <;> decide
    have result : i.resultAt (fun q => (final.mem[(layout.backing q).toNat]?).getD 0)
        ((readGpr final 10#5).getD 0).toNat := by
      rw [returned.regs.gprs, Option.getD_some, statusCode]
      apply Invocation.result_of_supplier
      apply Call.resultAt_transport (show i.call.valid s.mem.read8 from ⟨ready.encoded, ready.sized⟩)
        (decode_result_at value)
      intro r inCall addr inside
      have held : p.footprint i.call addr :=
        ⟨r, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ inCall)), inside⟩
      exact (congrArg (·.read8 addr) stableMemory).symm.trans (returned.ram addr (observed addr held)).symm
    refine ⟨final, asts, serial, retired, by simpa only [events, List.length_map] using count,
      returned, system, effects, frame, idle, returned.regs.pc.trans (congrArg some destination),
      ?_, result, stableMemory.trans memory, ?_, ?_, fun q held => returned.ram q (observed q held)⟩
    · intro r saved
      rw [returned.regs.gprs, view.regs.gprs, path.decode_saved saved]
    · intro addr outside
      rw [show serial.mem = _ from stableMemory.trans memory]
      exact decode_serial_outside s.mem i.bytes ready.sized.1 outside
    · intro addr header
      rw [show serial.mem = _ from stableMemory.trans memory]
      exact decode_serial_size_word s.mem i.bytes ready.sized header
  · intro event rest seen
    have member : event ∈ events := by
      rcases seen with direct | ⟨earlier, eq⟩
      · change events = _ at direct
        rw [direct]
        exact List.mem_cons_self
      · change events = _ at eq
        rw [eq]
        exact List.mem_append_right _ List.mem_cons_self
    unfold StackAccess
    constructor
    · rw [stack event member, ready.noStack]
      simp
    · intro addr _ inside
      have h : p.stack.base.toNat ≤ addr.toNat ∧ addr.toNat < p.stack.base.toNat + p.stack.bytes := inside
      rw [ready.noStack] at h
      omega

end Discv5.RLPDecode.RISCV64User
