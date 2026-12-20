import ImportedProofs.Secp256k1Sign.EnterChildRISCV64
import ImportedProofs.Secp256k1Sign.LinkedGeometryRISCV64
import ImportedProofs.Secp256k1Sign.DigestCallRISCV64

namespace Discv5.IDSign.RISCV64

open Discv5.IDVerify.RISCV64 (hashLayout hashCallView HashLoad hash_scope_view hashCallView_project
  hashCallView_permissions)
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open AES128GHASH.RV64 (octets)
open Discv5.Copy.RISCV64 (Placement)
open Discv5.Hash.RISCV64 (NativeEntry HashSchedule HashNativeRun HashReturn hashMessage hashReference
  wrapperStack wrapperFrame)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState PeerWrite PeerPlatform PeerLocalPath
  SamePermission WrapperFetchPermission KeepsEager)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

private theorem entry_memory (edge : Edge) (linked : LinkLayout) (base : Addr) (s : CPU) :
    (edge.entryState linked base s).mem = s.mem := by
  unfold Edge.entryState
  change (s.put 1 (s.advance 4).pc).mem = s.mem
  simp only [CPU.put]

private theorem hash_entry_memory (linked : LinkLayout) (s : CPU) :
    (hashEntry linked s).mem = s.mem := by
  rw [hashEntry]
  exact entry_memory .digest linked (linkedAddress linked) s

theorem Edge.entry_preserves_register (edge : Edge) (linked : LinkLayout) (base : Addr) (s : CPU) (r : Reg)
    (notLink : r ≠ 1) (a : r ≠ 10) (b : r ≠ 11) (c : r ≠ 12) (d : r ≠ 13) :
    (edge.entryState linked base (edge.prepare s)).reg r = s.reg r := by
  have different : (1 : Nat) ≠ r.toNat := fun eq => notLink (BitVec.eq_of_toNat_eq eq.symm)
  have configured := (edge.arguments_effect s).2.1 r a b c d
  simpa [Edge.entryState, CPU.put, CPU.reg, different] using configured

attribute [local irreducible] Edge.prepare hashEntry linkedAddress

set_option maxRecDepth 200000 in
set_option maxHeartbeats 3000000 in
theorem hash_from_parent (linked : LinkLayout)
    {layout : TranslatedMemory} {ordinary : Addr → Prop} {p : Placement}
    {entered m : RegisterMachine} {initial s : CPU} {input : Input}
    (platform : PeerPlatform layout ordinary entered initial)
    (view : VirtualState layout m s) (sys : SystemRegistersAgree entered m)
    (rights : SamePermission initial s) (ram : RAMFrame ordinary entered m)
    (pc : s.pc = linkedAddress linked + BitVec.ofNat 64 Edge.digest.setupOffset)
    (code : ∀ site ∈ Edge.digest.site linked :: Edge.digest.arguments linked,
      let addr := linkedAddress linked + BitVec.ofNat 64 site.offset
      addr.toNat % 2 = 0 ∧ WrapperFetchPermission { s with pc := addr } ∧
        instructionBits s.mem addr = site.encoding.fetchResult)
    (loader : let hash := hashEntry linked (Edge.digest.prepare s)
      HashLoad layout ordinary p (hashImage linked) entered (hashCallView layout hash initial)
        (hashCallView layout hash hash))
    (sha : (hashEntry linked (Edge.digest.prepare s)).reg 13 = 0)
    (preimage : (hashMessage (hashEntry linked (Edge.digest.prepare s))).bytes = input.preimage)
    (observed : ∀ i : Fin 32,
      layout.observed ((hashEntry linked (Edge.digest.prepare s)).reg 12 + BitVec.ofNat 64 i.val))
    (argumentPeers : List (Option (PeerWrite layout ordinary)))
    (ticks : argumentPeers.length = (Edge.digest.arguments linked).length)
    (callPeer : Option (PeerWrite layout ordinary))
    (schedule : let hash := hashEntry linked (Edge.digest.prepare s)
      HashSchedule (hashLayout layout hash) ordinary (hashImage linked) (hashCallView layout hash hash)) :
    let base := linkedAddress linked
    let hash := hashEntry linked (Edge.digest.prepare s)
    ∃ ready child final events out,
      ScheduledLocal layout ordinary linked base m argumentPeers (Edge.digest.arguments linked)
        (wrapperObservations s (Edge.digest.arguments linked)) ready ∧
      PeerLocalPath layout ordinary ready [callPeer] [(Edge.digest.site linked).instr] child ∧
      (∀ a ∈ Edge.digest.fetches linked base, a.Within layout.observed) ∧
      Discv5.Reseed.RISCV64.NativeEffects ready child ∧
      HashNativeRun (hashLayout layout hash) ordinary (hashImage linked) (hashCallView layout hash hash) schedule child events final ∧
      VirtualState layout final out ∧ SystemRegistersAgree entered final ∧ RAMFrame ordinary entered final ∧
      SamePermission initial out ∧ out.pc = base + 0x5e#64 ∧ HashReturn hash out (hashReference hash) ∧
      out.reg 3 = s.reg 3 ∧ out.reg 4 = s.reg 4 ∧
      octets out.mem (hash.reg 12) 32 = input.digest.toList ∧
      (∀ a, ¬(wrapperStack hash).Contains a →
        ¬(Crypto.Baseline.Region.mk (wrapperFrame hash - 480#64) 480).Contains a →
        ¬(Crypto.Baseline.Region.mk (hash.reg 12) 32).Contains a → out.mem.read8 a = s.mem.read8 a) ∧
      KeepsEager s.mem out.mem := by
  let base := linkedAddress linked
  obtain ⟨ready, child, setup, call, projected, stable, frame, branchEffects, branchSeen⟩ :=
    Edge.digest.enter_child linked base platform view sys rights ram pc code
      (linked_call_alignment .digest linked) argumentPeers ticks callPeer
  rw [← show hashEntry linked (Edge.digest.prepare s) =
      Edge.digest.entryState linked base (Edge.digest.prepare s) by rw [hashEntry]] at projected
  have resume := (hash_link linked (Edge.digest.prepare s) (Edge.digest.prepared_pc linked base s pc)).2
  have original := (hash_entry_memory linked (Edge.digest.prepare s)).trans (Edge.digest.arguments_effect s).2.2
  have stableRights : SamePermission initial (hashEntry linked (Edge.digest.prepare s)) :=
    fun a => (rights a).trans ((congrArg (fun mem => mem.perm a) original).symm)
  let hash := hashEntry linked (Edge.digest.prepare s)
  have scopedView : VirtualState layout child (hashCallView layout hash hash) :=
    hash_scope_view.mp (hashCallView_project projected)
  have admitted := loader.nativeEntry scopedView (sys.trans stable) (hashCallView_permissions stableRights) (ram.trans frame)
  obtain ⟨final, events, out, ran, resultView, system, ramStable, permissions, result, gp, tp, digest, preserve, eager⟩ :=
    hash_boundary_scoped admitted schedule sha preimage observed
  refine ⟨ready, child, final, events, out, setup, call, branchSeen, (Discv5.Reseed.RISCV64.applyPeer_effects _ _).trans branchEffects, ran, resultView, sys.trans (stable.trans system),
    ram.trans (frame.trans ramStable), ?_, result.returns.trans resume, result, ?_, ?_, digest, ?_, ?_⟩
  · intro a
    exact (rights a).trans ((congrArg (fun mem => mem.perm a) original).symm.trans (permissions a))
  · apply gp.trans
    rw [hashEntry]
    exact Edge.digest.entry_preserves_register linked base s 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  · apply tp.trans
    rw [hashEntry]
    exact Edge.digest.entry_preserves_register linked base s 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro a wrapper sha output
    exact (preserve a wrapper sha output).trans (congrArg (fun mem => mem.read8 a) original)
  · intro a ready
    exact eager a (by rwa [original])

end Discv5.IDSign.RISCV64
