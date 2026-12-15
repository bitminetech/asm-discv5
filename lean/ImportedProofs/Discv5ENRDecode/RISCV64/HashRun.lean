import ImportedProofs.Discv5ENRDecode.RISCV64.HashProjection
import Proofs.Discv5IDVerifyRISCV64HashRegisters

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

open Discv5.Hash.RISCV64 (ChildFootprint DigestTrace DigestReady complete_hash_run SameHashPublic)
open Discv5.IDVerify.RISCV64 (hashCallMemory_octet hashCallView_message)

def innerStack (s : CPU) : Region := ⟨wrapperFrame s - 432#64, 432⟩
def output (s : CPU) : Region := ⟨s.reg 12, 32⟩

theorem areas {before after : RegisterMachine} {events : List Access} {footprint : ChildFootprint}
    {sched : HashSchedule layout ram kind u}
    (trace : DigestTrace layout ram kind u sched t footprint before v events after)
    (selected : u.reg 13 ≠ 0) (ready : DigestReady kind u t) :
    footprint.stack = innerStack u ∧ footprint.output = output u := by
  cases trace with
  | sha eq => exact False.elim (selected eq)
  | keccak call =>
    change Region.mk (call.cpu.reg 2 + 18446744073709551184#64) 432 = innerStack u ∧
      Region.mk (call.cpu.reg 11) 32 = output u
    rw [ready.stack, ready.output]
    simp [innerStack, output, BitVec.sub_eq_add_neg]

noncomputable def childSchedule (kind : Discv5.Hash.RISCV64.LinkedImage) (u : CPU)
    (env : Nat → Option (PeerWrite layout ram)) (tick : Nat) :
    HashSchedule (hashLayout layout u) ram kind (hashCallView layout u u) :=
  schedule kind (hashCallView layout u u) (fun i => (env i).map (hashPeer u)) tick

theorem platform_regs {before after : RegisterMachine} {events : List Access}
    {footprint : ChildFootprint} {sched : HashSchedule layout ram kind u}
    (entry : NativeEntry layout ram place kind u m)
    (setup : Discv5.Hash.RISCV64.SetupTrace layout ram kind u sched.setup m before)
    (digest : DigestTrace layout ram kind u sched t footprint before v events after)
    (selected : u.reg 13 ≠ 0) :
    PlatformRegs u (Discv5.Hash.RISCV64.restored kind
      (Discv5.Hash.RISCV64.restoreEntrance (Discv5.Hash.RISCV64.digestKind (u.reg 13)) v)) := by
  have last := Discv5.IDVerify.RISCV64.hash_restore_registers kind
    (Discv5.Hash.RISCV64.digestKind (u.reg 13)) v
  cases digest with
  | sha eq => exact False.elim (selected eq)
  | keccak call _ _ _ _ _ _ view kept =>
    have first := Discv5.IDVerify.RISCV64.hash_setup_registers entry.geometry entry.code
      entry.executable entry.pc entry.platform entry.view entry.copy sched.setup setup view
    intro r h
    rcases h with rfl | rfl
    · exact last.1.trans ((kept 3 (by decide)).trans first.1)
    · exact last.2.trans ((kept 4 (by decide)).trans first.2)

def Run (kind : Discv5.Hash.RISCV64.LinkedImage) (u : CPU)
    (env : Nat → Option (PeerWrite layout ram)) (tick : Nat) (m : RegisterMachine)
    (events : List Access) (out : RegisterMachine) : Prop :=
  HashNativeRun (hashLayout layout u) ram kind (hashCallView layout u u)
    (childSchedule kind u env tick) m events out

structure Effect (u v : CPU) : Prop where
  result : HashReturn u v (hashReference u)
  reads : KeepsReads u v
  frame : ∀ a, ¬(wrapperStack u).Contains a → ¬(innerStack u).Contains a → ¬(output u).Contains a →
    v.mem.cells a = u.mem.cells a

set_option maxHeartbeats 18000000 in
theorem execute (entry : NativeEntry (hashLayout layout u) ram place kind (hashCallView layout u u) m)
    (here : Live layout ram start s m u) (selected : u.reg 13 ≠ 0)
    (env : Nat → Option (PeerWrite layout ram)) (tick : Nat) :
    ∃ out events v, Run kind u env tick m events out ∧ Live layout ram start s out v ∧ Effect u v := by
  obtain ⟨before, after, final, child, raw, footprint, events, setup, digest, ready,
    returned, view, stable, ramFrame, result, frame⟩ :=
      complete_hash_run entry.geometry entry.code entry.executable entry.pc entry.count entry.returnEven
        entry.platform entry.view entry.copy (entry.digest.admit entry.geometry) (childSchedule kind u env tick)
  have run : Run kind u env tick m (hashObservations kind (hashCallView layout u u) events) final :=
    HashNativeRun.performed setup digest ready returned
  have effects := _root_.RISCV64.discv5_hash.equal.effects.2 _ _ _ _ _ _ _ _ run
  obtain ⟨stack, dst⟩ := areas digest selected ready
  rw [stack, dst] at frame
  refine ⟨final, _, _, run, ⟨project_view view, here.system.trans stable, here.frame.trans ramFrame,
    here.effects.trans effects, (fun p => (here.perms p).trans (project_perm _ _ p)),
    (fun r h => ((platform_regs entry setup digest selected) r h).trans (here.fixed r h))⟩,
    project_result result, project_reads _ _, ?_⟩
  intro a wrapper inside outside
  exact if_pos ((frame a wrapper inside outside).trans (hashCallMemory_octet layout u u.mem a))

theorem same_cost (kind : Discv5.Hash.RISCV64.LinkedImage) (h : SameHashPublic u v) :
    cost kind u = cost kind v := by
  simp only [cost, hashSetupSteps, digestSteps, Crypto.Keccak256.RISCV64.callCode,
    hashMessage, Discv5.Hash.RISCV64.rawBytes_size, h.count]

end HashCall

end Discv5.ENRDecode.RISCV64
