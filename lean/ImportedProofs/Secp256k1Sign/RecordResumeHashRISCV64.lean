import ImportedProofs.Secp256k1Sign.RecordSignedRunRISCV64
import ImportedProofs.Secp256k1Sign.RecordPayloadRunRISCV64

namespace Discv5.RecordBuild.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.HMACSHA256 (stackRegion regionSlice regionSlice_inside)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState NativeEffects SamePermission PeerPlatform
  PeerWrite PeerLocalPath applyPeer applyPeer_effects)
open Discv5.Copy.RISCV64 (Placement)
open Discv5.RLPBytes.RISCV64 (textRegion CodeLoaded)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.Hash.RISCV64 (wrapperStack wrapperFrame)
set_option maxRecDepth 46000
set_option maxHeartbeats 3500000

variable {layout : TranslatedMemory} {p : Placement} {l : LinkLayout} {state work : Addr}
  {initial s t : CPU} {entered m u : RegisterMachine} {x : Input} {sk : Vector UInt8 32}
  {plan : Policy layout p} {tick : Nat}

def remainingText (l : LinkLayout) (q : Addr) :=
  (∃ j < (image l).length, q = linkedAddress l + BitVec.ofNat 64 j) ∨
    (textRegion (bytePC l)).Contains q ∨ extraText l q

structure TextApart (l : LinkLayout) (work : Addr) : Prop where
  lower : ∀ q, remainingText l q → ¬(stackRegion work 2224).Contains q
  upper : ∀ q, remainingText l q → ¬(workspaceRegion work).Contains q

theorem CallerCode.kept {linked : LinkLayout} {s t : CPU}
    (loaded : CallerCode linked s) (perm : SamePermission s t)
    (kept : ∀ p, remainingText linked p → t.mem.read8 p = s.mem.read8 p) :
    CallerCode linked t := by
  constructor
  · intro j fit
    rw [← perm]
    exact loaded.executable j fit
  intro site member
  obtain ⟨aligned, fetch, bits⟩ := loaded.instructions site member
  have bounds := site_fetch_bytes linked site member
  have same : ∀ j < 4, t.mem.read8 (linkedAddress linked + BitVec.ofNat 64 site.offset + BitVec.ofNat 64 j) =
      s.mem.read8 (linkedAddress linked + BitVec.ofNat 64 site.offset + BitVec.ofNat 64 j) := by
    intro j inside
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact kept _ (.inl ⟨site.offset+j,by omega,rfl⟩)
  obtain ⟨rights, eq⟩ := Discv5.IDSign.RISCV64.retained_fetch perm same fetch
  exact ⟨aligned, rights, eq.trans bits⟩

theorem Ready.text (start : Ready layout p l initial entered s m)
    (os : LoopPlatform layout p l state work initial entered)
    (map : VirtualState layout u t) (sys : SystemRegistersAgree m u) (ram : RAMFrame p.ordinary m u)
    (perms : SamePermission s t)
    (kept : ∀ q, remainingText l q → t.mem.read8 q = s.mem.read8 q) :
    Ready layout p l initial entered t u := by
  have code := start.caller.kept perms kept
  refine ⟨map,code,?_,start.sys.trans sys,start.ram.trans ram,
    fun q => (start.perms q).trans (perms q),
    fun q code exec => (kept q (.inr (.inr code))).trans (start.extra q code exec)⟩
  intro j fit
  have bound : j < 112 := by
    have size : RLPBytes.Image.riscv64Bytes.length ≤ 112 := by decide +kernel
    omega
  have inside : (textRegion (bytePC l)).Contains (bytePC l + BitVec.ofNat 64 j) :=
    offset_in (field_geometry l .key).1 bound
  have seen := os.observedCode _ inside
  have first := start.bytes j fit
  change (m.mem[(p.physical (bytePC l + BitVec.ofNat 64 j)).toNat]?).getD 0 = _ at first
  change (u.mem[(p.physical (bytePC l + BitVec.ofNat 64 j)).toNat]?).getD 0 = _
  rw [os.mapping,start.view.ram _ seen] at first
  rw [os.mapping,map.ram _ seen,kept _ (.inr (.inl inside)),first]

theorem HashRun.ready {events}
    (run : HashRun layout p l state work x s m plan tick u t events)
    (start : Ready layout p l initial entered (digestCall l s) m)
    (os : LoopPlatform layout p l state work initial entered)
    (room : SignSpace state work 2224) (apart : TextApart l work) :
    Ready layout p l initial entered t u := by
  refine start.text os run.view run.sys run.frame run.perms ?_
  intro q code
  apply Crypto.ARM64.Imported.read8_of_cell
  apply run.outside
  have sp : (digestCall l s).reg 2 = work - 112 := by rw [← run.top];bv_omega
  constructor
  · have outer : wrapperStack (digestCall l s) = regionSlice (stackRegion work 2224) 1664 448 := by
      simp only [wrapperStack,wrapperFrame,sp,regionSlice,stackRegion]
      congr 1
      bv_omega
    have inner : (⟨wrapperFrame (digestCall l s) + 0xfffffffffffffe50#64,432⟩ : Crypto.Baseline.Region) =
        regionSlice (stackRegion work 2224) 1232 432 := by
      simp only [wrapperFrame,sp,regionSlice,stackRegion]
      apply congrArg (fun a => (⟨a,432⟩ : Crypto.Baseline.Region))
      bv_omega
    rw [scratch,outer,inner]
    rintro (hit | hit)
    · exact apart.lower q code (regionSlice_inside _ _ _ room.valid (by change 1664 + 448 ≤ 2224;decide) q hit)
    · exact apart.lower q code (regionSlice_inside _ _ _ room.valid (by change 1232 + 432 ≤ 2224;decide) q hit)
  · rw [run.dst]
    exact fun hit => apart.upper _ code (room.message_inside _ hit)

end Discv5.RecordBuild.RISCV64
