import ImportedProofs.Discv5ENRDecode.RISCV64.HashHost

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.RISCV64.LinuxRAM (RAMFrame mappedBytes)
open Crypto.AES128CTR.RISCV64 (validAES)

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000


namespace HashCall

open Crypto.Baseline (Region)
open Crypto.Reference (ByteList)
open Discv5.Hash.RISCV64
  (NativeEntry HashSchedule HashNativeRun HashReturn wrapperStack wrapperFrame hashReference hashMessage
    wrappedAddress hashObservations digestArgsBlock restoreBlock prefixBlock)
open Discv5.IDVerify.RISCV64
  (hashLayout hashPeer hashCallView hashCallMemory hashSetupSteps peerWindow peerWindow_length)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Discv5.Copy.RISCV64 (Placement)
open AES128GHASH.RV64 (octets)
variable {s u v t : CPU} {linked : LinkedImage} {input : ByteList} {size : Nat} {rows : Array Rlp.Reference.Record}
  {layout : TranslatedMemory} {ram : Addr → Prop} {m start out : RegisterMachine}
  {kind : Discv5.Hash.RISCV64.LinkedImage} {place : Placement}
  {env : Nat → Option (PeerWrite layout ram)} {tick : Nat}

open Discv5.Hash.RISCV64 (SameHashPublic KeccakAccess RawDigestLoans loanBefore loan_regs loan_memory
  OuterRaw keccakFootprintFor keccak_table_address message_valid saveLocations wrapperText)
open Crypto.Keccak256.RISCV64 (callMemory codeBytes instructions)
open Crypto.Keccak256 (byteLength)
open Crypto.Baseline (Authority)
open Discv5.IDVerify.RISCV64 (HashCopyLoader hashCallMemory_octet hashCallMemory_exec hashCallMemory_read
  hashCallMemory_write hashCallView_project hash_call_platform)
variable {authority : Authority}


open Discv5.Hash.RISCV64 (stackExtent)
variable {which : Purpose} {n : Nat} {placement : CopyLayout}

theorem Mapping.digest (map : Mapping layout ram place linked start s which n)
    (image : Image linked s) (a : At linked s which n u)
    (b : Buffers s input size) (f : Frozen s u) (reads : KeepsReads s u)
    (here : Live layout ram start s m u) :
    RawDigestLoans (hashLayout layout u) ram (binding linked) (hashCallView layout u u) m := by
  have entering := a.scoped layout
  have selected : (hashCallView layout u u).reg 13 ≠ 0 := by rw [entering.mode]; decide
  refine ⟨slots layout b a.sp reads, fun bad => False.elim (selected bad), ?_⟩
  intro _
  obtain ⟨auth, authority, memory, virtual⟩ := map.keccakMap
  have same := (template_at linked s a.valid).same entering
  have fit := entering.count.trans_le (Purpose.bound entering.valid)
  refine ⟨auth, transfer same (image.table layout f) fit authority, outer_transfer same memory, ?_, ?_⟩
  · intro j hj hit
    exact image.fixed j hj (b.stack.writes _ (b.children _ (wrapper_inside b entering.sp _ hit)))
  · intro child native ready view stable frame actual
    exact virtual _ _ _ entering ready view (here.system.trans stable) (here.frame.trans frame) actual

theorem Mapping.admit (map : Mapping layout ram place linked start s which n)
    (host : ScanHost layout ram linked start s input size placement)
    (image : Image linked s) (a : At linked s which n u)
    (st : ScanState linked s input rows u) (here : Live layout ram start s m u) :
    NativeEntry (hashLayout layout u) ram place (binding linked) (hashCallView layout u u) m := by
  have entering := a.scoped layout
  refine ⟨geometry layout host.buffers a.sp a.mode here.perms, ?_,
    entering.count.trans_le (Purpose.bound entering.valid), ?_, entering.pc.trans (bound_hash _),
    image.hash layout st.frozen, ?_, hash_call_platform (here.platform host.platform),
    hashCallView_project here.view, map.copy_ready host a st.frozen here,
    map.digest image a host.buffers st.frozen st.permissions here, ?_, fun _ owns => owns.2⟩
  · rw [stackExtent, entering.mode, if_neg (by decide)]
    exact capacity_ok host.buffers entering.sp
  · rw [entering.link]
    cases which <;> cases linked <;> decide +kernel
  · rw [← bound_hash]
    exact (hashCallMemory_exec _ _ _ _ _).trans ((sameExec here.perms _ _).trans image.exec)
  · intro i
    rw [entering.dst]; exact map.observed i

/-- Keep the checked hash entry with its run for clients that also need
to replay the underlying retirements across the wrapper boundary. -/
structure Checked (kind : Discv5.Hash.RISCV64.LinkedImage) (u : CPU)
    (env : Nat → Option (PeerWrite layout ram)) (tick : Nat) (m : RegisterMachine)
    (events : List Access) (out : RegisterMachine) : Prop where
  path : Run kind u env tick m events out
  entry : ∃ place, NativeEntry (hashLayout layout u) ram place kind (hashCallView layout u u) m
  selected : u.reg 13 ≠ 0

theorem Mapping.run (map : Mapping layout ram place linked start s which n)
    (host : ScanHost layout ram linked start s input size placement)
    (image : Image linked s) (a : At linked s which n u)
    (st : ScanState linked s input rows u) (here : Live layout ram start s m u)
    (env : Nat → Option (PeerWrite layout ram)) (tick : Nat) :
    ∃ out events v, Checked (binding linked) u env tick m events out ∧ Live layout ram start s out v ∧
      ScanState linked s input rows v ∧ Effect u v ∧ AuthFrame s u v ∧
      v.pc = resumePC linked which.site ∧ v.reg 10 = 0#64 ∧
      octets v.mem (which.dst s) 32 = (EthLib.Cryptography.Hash.Keccak.keccak256 (hashMessage u).bytes).toList := by
  obtain ⟨out, events, v, run, live, effect⟩ := execute (map.admit host image a st here) here
    (by rw [a.mode]; decide) env tick
  have frame := a.effect host.buffers host.enough effect
  exact ⟨out, events, v, ⟨run,⟨_,map.admit host image a st here⟩,by rw [a.mode]; decide⟩,
    live, frame.restore host.buffers host.enough st host.entry live.perms
    effect.reads (effect.cursor st.reading.cursor), effect, frame, a.resume effect⟩

end HashCall

end Discv5.ENRDecode.RISCV64
