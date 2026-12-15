import ImportedProofs.Discv5ENRDecode.RISCV64.EndpointHit

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.RISCV64.LinuxRAM (RAMFrame mappedBytes)
open Crypto.AES128CTR.RISCV64 (validAES)

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000


open Rlp.Reference
open Portable (wireRowBytes)
open EthLib.Networking.Enr (Enr KEY_ID KEY_IP KEY_UDP KEY_IP6 KEY_UDP6 keyLt checkKeys flatten)
open EthLib.Serialization.Rlp (Item)
open Crypto.Reference (ByteList)

variable {wire : ByteArray} {rows : Array Record} {i n : Nat} {key value : Record} {s t : CPU}
  {m last : Memory} {flags count : Addr} {prev : Option Record} {result : Bool} {input : ByteList}

open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta write64_cells_outside
  read32_of_cells entry_read64_cells read8_of_cell)
open Portable (PairOutputRows pairRowWords)

variable {size j k len width : Nat} {m' m'' : Memory} {pairs : List (ByteArray × Item)}

variable {prior : EndpointBytes} {slot : EndpointSlot} {item : Item}

theorem Iteration.endpoints (run : Iteration s input rows i n (savedLength s m (recordAt rows i)) m')
    (seen : ObservedEndpoints s m prior) (b : Buffers s input size)
    (wf : WellFormed rows input.bytes) (present : i + 1 < rows.size) (room : n < 128) :
    (∀ slot : EndpointSlot, wireRowBytes input.bytes (recordAt rows i) = slot.key →
      ObservedEndpoints s m' (prior.update slot (itemAt rows input.bytes (i+1)))) ∧
    ((∀ slot : EndpointSlot, wireRowBytes input.bytes (recordAt rows i) ≠ slot.key) →
      ObservedEndpoints s m' prior) := by
  have ready : ObservedEndpoints s (publishMem s (savedLength s m (recordAt rows i)) rows i n) prior :=
    seen.transfer ((b.hold_local (by decide) 112 (by decide) _ _).trans
      (b.hold_pair (by decide) room (.inl (by omega)) _ _ _))
  rw [run.mem]
  unfold pairAction
  constructor
  · intro slot same
    cases kind : (recordAt rows (i+1)).kind with
    | list =>
      rw [itemAt.eq_def, dif_pos present]
      simp only [kind, action, reduceCtorEq, ↓reduceIte]
      cases slot <;> exact ready
    | bytes =>
      have fields := (wf.record _ present).2.2
      rw [kind] at fields
      rw [wireRowBytes_item present kind]
      exact ready.hit b run.wire fields.2 kind same
  · intro other
    exact ready.miss b other

theorem endpoints_cons {k : ByteArray}
    (ordered : ((k,item) :: pairs).Pairwise (fun a b => keyLt a.1 b.1))
    (same : k = slot.key) :
    endpointsAfter prior ((k,item) :: pairs) = endpointsAfter (prior.update slot item) pairs := by
  have absent := noDuplicateEndpoint ordered same
  subst k
  funext other
  by_cases eq : other = slot
  · subst other
    cases pub : slot.decode item <;>
      simp [endpointsAfter, EndpointBytes.update, EndpointBytes.withSlot, lookupEndpoint_cons, absent, pub]
  · have distinct : slot.key ≠ other.key := by
      cases slot <;> cases other <;> first | exact (eq rfl).elim | decide
    cases pub : slot.decode item <;>
      simp [endpointsAfter, EndpointBytes.update, EndpointBytes.withSlot, lookupEndpoint_cons, distinct, eq, pub]

theorem Emitted.endpoints (run : Emitted s input rows i n m last pairs)
    (seen : ObservedEndpoints s m prior)
    (b : Buffers s input size)
    (wf : WellFormed rows input.bytes) (ordered : pairs.Pairwise (fun a b => keyLt a.1 b.1)) :
    ObservedEndpoints s last (endpointsAfter prior pairs) := by
  induction run generalizing prior with
  | done => exact seen
  | @step i n m mid last rest inside present _ room _ writes _ ih =>
    obtain ⟨hit, miss⟩ := writes.endpoints seen b wf present room
    have later := (List.pairwise_cons.mp ordered).2
    by_cases has : ∃ slot : EndpointSlot, wireRowBytes input.bytes (recordAt rows i) = slot.key
    · obtain ⟨slot, same⟩ := has
      rw [rowPair, endpoints_cons ordered same]
      exact ih (hit slot same) later
    · have other (slot : EndpointSlot) : wireRowBytes input.bytes (recordAt rows i) ≠ slot.key :=
        fun eq => has ⟨slot, eq⟩
      have expected : endpointsAfter prior (rowPair input.bytes rows i :: rest) = endpointsAfter prior rest := by
        funext slot
        simp [rowPair, endpointsAfter, lookupEndpoint_cons, other slot]
      rw [expected]
      exact ih (miss other) later

theorem ScanResult.endpoints {record : Enr} {point : ByteArray}
    (res : ScanResult s t input rows m record point) (b : Buffers s input size)
    (wf : WellFormed rows input.bytes) (blank : BlankOutput s m) :
    ObservedEndpoints s t.mem (endpointsAfter (fun _ => none) record.pairs) := by
  have held : Held s m (scanMemory s input rows (savedSignature s m)) 80 48 :=
    (b.hold_local (by decide) 120 (by decide) _ _).trans
      (b.hold_word (k := 72) (by decide) (by decide) (by decide) _ _)
  exact res.output.endpoints ((blank.endpoints b.output.valid).transfer held) b wf
    (checkKeys_pairwise res.required.ordered)

end Discv5.ENRDecode.RISCV64
