import ImportedProofs.Discv5ENRDecode.X86EndpointHit
import ImportedProofs.Discv5ENRDecode.X86EndpointMiss

namespace Discv5.ENRDecode.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset)
open Crypto.Poly1305.X86_64 (CodeAuthority DataPermitted DataGrants)
open Crypto.X86_64 (savedReg)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC Returned)

open Rlp.Reference (Record recordAt)
open Portable (wireRowBytes)
open EthLib.Networking.Enr (KEY_ID KEY_IP KEY_IP6 KEY_UDP KEY_UDP6)

variable {base : Val} {layout : LinkLayout} {s t u : Cpu} {a : Authority} {off : Nat}
  {wire : ByteArray} {rows : Array Record}

set_option maxRecDepth 14000
set_option maxHeartbeats 3000000



variable {i n extent : Nat} {v : Cpu} {key value : Record}

open Rlp.Reference (WellFormed)

variable {prev : Option Record} {flags : Val}

open Discv5.Bucket.X86_64 (offset_in read_written_byte read_write_word)
open Discv5.Copy.X86_64 (readBytes)
open Portable (PairOutputRows pairRowWords SpanWords rowValueFields truncateWord)
open EthLib.Networking.Enr (Enr)
open EthLib.Serialization.Rlp (Item)

variable {m m' last : Mem} {j k width : Nat} {ptr : Val} {pairs : List (ByteArray × Item)}

variable {base : Val} {layout : LinkLayout} {a : Authority} {mask : Val}

variable {record : Enr} {point : ByteArray} {bytes : List UInt8}

open EthLib.Networking.Enr (keyLt)

variable {prior : EndpointBytes} {slot : EndpointSlot} {item : Item}

open Rlp.Reference (itemAt)

theorem Iteration.endpoints (run : Iteration s off wire rows i n m m')
    (seen : ObservedEndpoints s m prior)
    (h : CountRights base layout a s wire) (o : OutputRights s a off wire)
    (wf : WellFormed rows wire) (present : i + 1 < rows.size) (room : n < 128) :
    (∀ slot : EndpointSlot, wireRowBytes wire (recordAt rows i) = slot.key →
      ObservedEndpoints s m' (prior.update slot (itemAt rows wire (i+1)))) ∧
    ((∀ slot : EndpointSlot, wireRowBytes wire (recordAt rows i) ≠ slot.key) →
      ObservedEndpoints s m' prior) := by
  obtain ⟨start, mid, first, input, eff, final⟩ := run
  have ready : ObservedEndpoints s
      (pairMemory s start n (recordAt rows i) (recordAt rows (i+1))) prior :=
    (seen.same first).transfer fun _ _ _ hi =>
      stored_range _ _ _ _ room (by omega) (Or.inl (by unfold pairOffset; omega))
  unfold pairAction at eff
  constructor
  · intro slot same
    apply ObservedEndpoints.same _ final
    cases kind : (recordAt rows (i+1)).kind with
    | list =>
      rw [itemAt.eq_def, dif_pos present]
      dsimp only
      rw [kind]
      simp only [action, kind, reduceCtorEq, ↓reduceIte, fieldEffect] at eff
      subst mid
      cases slot <;> exact ready
    | bytes =>
      have fields := (wf.record _ present).2.2
      rw [kind] at fields
      rw [wireRowBytes_item present kind]
      exact ready.hit input fields.2 eff kind same
  · intro other
    exact (ready.miss h o eff other).same final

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

theorem Emitted.endpoints (run : Emitted s off wire rows i n m last pairs)
    (seen : ObservedEndpoints s m prior)
    (h : CountRights base layout a s wire) (o : OutputRights s a off wire)
    (wf : WellFormed rows wire) (ordered : pairs.Pairwise (fun a b => keyLt a.1 b.1)) :
    ObservedEndpoints s last (endpointsAfter prior pairs) := by
  induction run generalizing prior with
  | done => exact seen
  | @step i n m mid last rest inside present _ room _ writes _ ih =>
    obtain ⟨hit, miss⟩ := writes.endpoints seen h o wf present room
    have later := (List.pairwise_cons.mp ordered).2
    by_cases has : ∃ slot : EndpointSlot, wireRowBytes wire (recordAt rows i) = slot.key
    · obtain ⟨slot, same⟩ := has
      rw [rowPair, endpoints_cons ordered same]
      exact ih (hit slot same) later
    · have other (slot : EndpointSlot) : wireRowBytes wire (recordAt rows i) ≠ slot.key :=
        fun eq => has ⟨slot, eq⟩
      have expected : endpointsAfter prior (rowPair wire rows i :: rest) = endpointsAfter prior rest := by
        funext slot
        simp [rowPair, endpointsAfter, lookupEndpoint_cons, other slot]
      rw [expected]
      exact ih (miss other) later

end Discv5.ENRDecode.X86_64
