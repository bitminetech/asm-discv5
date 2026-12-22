import ImportedProofs.Discv5ENRDecode.X86Execution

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

variable {events : List Discv5.Zero.X86_64.Observation}
  {len : 0 < wire.size ∧ wire.size ≤ 300} {trace : List Rlp.Baseline.Event}
  {sha keccak : Val} {sw kw : UInt32} {pointAuth verifyAuth : Authority}
  {z : Cpu} {capacity : Nat}

open Crypto.X86_64 (Event platformState)
variable {ops : List Event}

open Crypto.Baseline (BorrowScope AccessEvent CallAccess DataRace)
open Crypto.X86_64 (ReportedAccess)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
variable {outer : BorrowScope} {e : Edge}

open Discv5.Hash.X86_64 (allEvents)
variable {left right : List Observation}

variable {fuel : Nat}

def ScanEvent.observe : ScanEvent → Observation
  | .scalar op => .scalar op
  | .load start op => .load start op
  | .copy op => .copy op

theorem ScanPath.observe {script : List ScanEvent} (p : ScanPath base layout a t u fuel script) :
    Execution base layout a pointAuth verifyAuth sha keccak sw kw s extent off wire t
      (script.map ScanEvent.observe) u ∧ (script.map ScanEvent.observe).length ≤ fuel := by
  induction p with
  | idle => exact ⟨.parent (.nil _), Nat.zero_le _⟩
  | parent run =>
    rw [List.map_map]
    exact ⟨.parent run.1, by rw [List.length_map]; exact run.2⟩
  | load site run =>
    simp only [seenLoad, List.map_append, List.map_map]
    refine ⟨.load site run, ?_⟩
    have size := run.entry.size
    rw [List.length_append, List.length_map, List.length_map, run.length]
    simp only [edgeTrace, List.length_cons, List.length_nil]
    omega
  | copy run =>
    simp only [seenCopy, List.map_append, List.map_map]
    refine ⟨.copy run, ?_⟩
    rw [List.length_append, List.length_map, List.length_map, run.length]
    exact le_rfl
  | trans _ _ first last =>
    rw [List.map_append]
    exact ⟨.trans first.1 last.1, by rw [List.length_append]; exact Nat.add_le_add first.2 last.2⟩
  | relax _ bound ih => exact ⟨ih.1, ih.2.trans bound⟩

theorem HashRun.ceiling {p : Val}
    (r : HashRun p sha keccak sw kw a t u n ops) :
    (allEvents p sha keccak t n ops).length ≤ 60333 := by
  apply r.bound.trans
  unfold Discv5.Hash.X86_64.instructionBound
  split <;> decide

theorem SignedPath.observe (p : SignedPath base layout a sha keccak sw kw s off wire rows t u) :
    ∃ obs, Execution base layout a pointAuth verifyAuth sha keccak sw kw s extent off wire t obs u ∧ obs.length ≤ 61000 := by
  cases p with
  | run sig content digest =>
    refine ⟨_, .trans (.trans (.parent sig.setup) (.copy sig.call))
      (.trans (.trans (.parent content.setup) (.header content.header))
        (.trans (.trans (.parent content.suffix.setup) (.copy content.suffix.call))
          (.trans (.parent digest.setup) (.hash digest.call)))), ?_⟩
    have bound := digest.call.run.ceiling
    have size := digest.call.run.entry.countBound
    unfold signedSize at size
    have header := content.header.bound
    have first := sig.call.length
    have last := content.suffix.call.length
    simp only [List.length_append, List.length_map, Crypto.P256.PointLoad.X86_64.parent_trace_length,
      Block.ops, edgeTrace, List.length_cons, List.length_nil]
    omega

private theorem observe_bounded (p : AuthPath base layout a pointAuth verifyAuth sha keccak sw kw s off wire rows t u)
    (pointLimit verifyLimit : Nat)
    (hp : Expand.maxSteps ≤ pointLimit)
    (hv : Discv5.IDVerify.Supplier.X86_64.acceptedBound ≤ verifyLimit) :
    ∃ obs, Execution base layout a pointAuth verifyAuth sha keccak sw kw s extent off wire t obs u ∧ obs.length ≤ pointLimit + verifyLimit + 130000 := by
  cases p with
  | invalid point _ _ =>
    refine ⟨_, .trans (.point point.call) (.parent point.branch), ?_⟩
    have bound := point.call.execution.bound.trans hp
    simp only [List.length_append, List.length_map,
      Crypto.P256.PointLoad.X86_64.parent_trace_length, Block.ops, edgeTrace, List.length_cons, List.length_nil]
    omega
  | checked point node verdict _ _ =>
    cases verdict with
    | run signed check last _ _ _ _ =>
      obtain ⟨_, path, bound⟩ := signed.observe (extent := extent) (pointAuth := pointAuth) (verifyAuth := verifyAuth)
      refine ⟨_, .trans (.trans (.point point.call) (.parent point.branch))
        (.trans (.trans (.parent node.setup) (.hash node.call))
          (.trans path (.trans (.verify check) (.parent last.1)))), ?_⟩
      have decompress := point.call.execution.bound.trans hp
      have hash := node.call.run.ceiling
      have verify := check.run.bound.trans hv
      have tail := last.2
      simp only [List.length_append, List.length_map,
        Crypto.P256.PointLoad.X86_64.parent_trace_length, Block.ops, edgeTrace, List.length_cons, List.length_nil]
      omega

theorem AuthPath.observe (p : AuthPath base layout a pointAuth verifyAuth sha keccak sw kw s off wire rows t u) :
    ∃ obs, Execution base layout a pointAuth verifyAuth sha keccak sw kw s extent off wire t obs u ∧ obs.length ≤ authenticationBudget :=
  observe_bounded p _ _ (Nat.le_refl _) (Nat.le_refl _)

theorem DecoderPath.observe (p : DecoderPath base layout a pointAuth verifyAuth sha keccak sw kw s extent off wire t u fuel) :
    ∃ obs, Execution base layout a pointAuth verifyAuth sha keccak sw kw s extent off wire t obs u ∧ obs.length ≤ fuel := by
  induction p with
  | parent run => exact ⟨_, .parent run.1, by rw [List.length_map]; exact run.2⟩
  | clear run =>
    refine ⟨_, .clear run, ?_⟩
    rw [List.length_append, List.length_map, List.length_map, run.length]
    simp only [clearPrefixTrace, checkedTrace, List.length_append, Crypto.P256.PointLoad.X86_64.parent_trace_length,
      List.length_cons, List.length_nil]
    decide
  | @parse t u len trace run =>
    refine ⟨_, .parse run, ?_⟩
    have small := len.2
    have bound := run.length
    simp only [List.length_append, List.length_map, parseTrace, lengthTrace]
    split <;> count_steps
  | scan run => exact ⟨_, run.observe⟩
  | auth run => exact run.observe
  | trans _ _ first last =>
    obtain ⟨_, l, hl⟩ := first
    obtain ⟨_, r, hr⟩ := last
    exact ⟨_, .trans l r, by rw [List.length_append]; exact Nat.add_le_add hl hr⟩
  | relax _ bound ih =>
    obtain ⟨seen, path, le⟩ := ih
    exact ⟨seen, path, le.trans bound⟩

end Discv5.ENRDecode.X86_64
