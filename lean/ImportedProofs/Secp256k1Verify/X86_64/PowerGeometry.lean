import ImportedProofs.Secp256k1Verify.X86_64.CallSiteReplay
import ImportedProofs.Secp256k1Verify.X86_64.FlagReplay
import ImportedProofs.Secp256k1PointAffine.X86_64.PowerAdmission

namespace Discv5.Imported.Secp256k1Verify.X86_64

open X86
open Crypto.Baseline (Authority Region)
open Crypto.HMACSHA256 (regionSlice stackRegion_slice regionSlice_inside regionSlice_valid
  regionSlices_disjoint disjoint_subsets frame_base_end)
open Crypto.X86_64 (Event read64_write64)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Keccak256 (byteLength)
open Crypto.P256.ModPow (encodeMont)
open Crypto.P256.ModPow.X86_64 (codeRegion childCodeRegion multiplierOffset initialModulus initialInverse
  initialBase initialOne returnSlot destination exponentInput constants Readable Writable)
open Crypto.P256.ModMul (Modulus)
open Discv5.Imported.Secp256k1PointAffine.X86_64 (PowerAdmission Readable.slice Writable.slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 600000

abbrev inverseSite := Site.inverse
def powerBase (s : Cpu) : Val :=
  Discv5.Imported.Secp256k1LiftX.X86_64.Routine.address (s.rip + 0x470#64) .power

structure PowerRegions (s out : Cpu) : Prop where
  frame : Crypto.P256.ModPow.X86_64.stack out = regionSlice (stack s) 736 176
  link : returnSlot out = regionSlice (stack s) 912 8
  output : Crypto.P256.ModPow.X86_64.destination out = regionSlice (stack s) 1560 32
  source : Crypto.P256.ModPow.X86_64.input out = regionSlice (stack s) 1656 32
  exponent : exponentInput out = regionSlice (linked s) 0x1958 32
  config : constants out = regionSlice (linked s) 0x1830 72

theorem inverse_geometry {s u : Cpu}
    (startSP : u.regs.get .rsp = s.regs.get .rsp - 888#64)
    (orderPtr : u.regs.get .r15 = s.rip + 0x1830#64)
    (ready : Prepared inverseSite s.rip u (inverseSite.preparedState u))
    (regs : (inverseSite.calledState u).regs = (inverseSite.preparedState u).regs.set .rsp (u.regs.get .rsp - 8#64)) :
    PowerRegions s (inverseSite.calledState u) := by
  let out := inverseSite.calledState u
  have sp : out.regs.get .rsp = s.regs.get .rsp - 896#64 := by
    rw [show out.regs = _ from regs, Regs.get_set_same, startSP, BitVec.sub_sub]
    rfl
  have ptr (r : GPR) (other : .rsp ≠ r) :
      out.regs.get r = (inverseSite.preparedState u).regs.get r := by
    rw [show out.regs = _ from regs, Regs.get_set_ne _ _ _ _ other]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold Crypto.P256.ModPow.X86_64.stack stack
    rw [sp, Crypto.HMACSHA256.stackRegion_slice _ _ _ _ (by decide)]
    simp [Crypto.HMACSHA256.stackRegion, BitVec.sub_sub]
  · unfold returnSlot stack
    rw [sp, stackRegion_slice _ _ _ _ (by decide)]
  · unfold Crypto.P256.ModPow.X86_64.destination stack
    rw [ptr .rdi (by decide), ready.destination, startSP, stackRegion_slice _ _ _ _ (by decide)]
    congr 1
    change (s.regs.get .rsp - 888#64) + 640#64 = (s.regs.get .rsp - 248#64)
    bv_omega
  · unfold Crypto.P256.ModPow.X86_64.input stack
    rw [ptr .rsi (by decide), ready.first, startSP, stackRegion_slice _ _ _ _ (by decide)]
    congr 1
    change (s.regs.get .rsp - 888#64) + 736#64 = (s.regs.get .rsp - 152#64)
    bv_omega
  · unfold exponentInput linked regionSlice
    rw [ptr .rdx (by decide), ready.second]
    rfl
  · unfold constants linked regionSlice
    rw [ptr .rcx (by decide), ready.modulus]
    exact congrArg (fun p => (⟨p, 72⟩ : Region)) orderPtr

set_option maxHeartbeats 5000000 in
theorem Entry.power_admission {s out : Cpu} {a : Authority} {pre : List Event} (h : Entry s a)
    (past : LinkedReplay (fullFamily s.rip) a s pre out)
    (region : PowerRegions s out) (sp' : out.regs.get .rsp = s.regs.get .rsp - 896#64)
    (pc : out.rip = powerBase s) (live : out.ms = none)
    (returnPC : out.mem.readSize .q (out.regs.get .rsp) = s.rip + 0x2b6#64)
    (modulo : Modulus (initialModulus out) (initialInverse out))
    (reduced : initialBase out < initialModulus out)
    (one : initialOne out = encodeMont (initialModulus out) 1) :
    PowerAdmission (powerBase s) out a := by
  have room : 896 ≤ (s.regs.get .rsp).toNat := by have := h.room; omega
  have noWrap := frame_base_end (s.regs.get .rsp) 896 room
  have stackSize := h.room
  have alignment := h.alignment
  have readFrame := Readable.slice h.stackRead 736 176 (by decide : 736 + 176 ≤ 1808)
  have writeFrame := Writable.slice h.stackWrite 736 176 (by decide : 736 + 176 ≤ 1808)
  have frameOwn := regionSlice_inside (stack s) 736 176 h.stackRead.extent (by decide : 736 + 176 ≤ 1808)
  have powerCode := h.executable (.lift .power)
  have mulAddr : (family s.rip).address (.lift .multiply) =
      powerBase s + BitVec.ofNat 64 multiplierOffset := by
    change s.rip + 0x470#64 + 0xec0#64 = (s.rip + 0x470#64 + 0xde0#64) + 0xe0#64
    rw [BitVec.add_assoc (s.rip + 0x470#64)]
    rfl
  have mulCode := h.executable (.lift .multiply)
  have grantedPower := past.keeps_code powerCode (h.code (.lift .power))
  have grantedMul := past.keeps_code mulCode (h.code (.lift .multiply))
  change Crypto.X86_64.Linked.CodeAuthority Crypto.P256.ModMul.X86_64.instructions
    ((family s.rip).address (.lift .multiply)) a at mulCode
  change Crypto.X86_64.FieldReplay.loaded Crypto.P256.ModMul.X86_64.instructions
    ((family s.rip).address (.lift .multiply)) out at grantedMul
  rw [mulAddr] at mulCode grantedMul
  refine {
    pc := pc, live := live, code := grantedPower, child := grantedMul,
    codeValid := ?_, childValid := ?_, codeAccess := powerCode, childAccess := mulCode,
    available := by rw [sp']; omega
    stackAlignment := by rw [sp']; omega
    source := by rw [region.source]; exact Readable.slice h.stackRead 1656 32 (by decide : 1656 + 32 ≤ 1808),
    exponent := by rw [region.exponent]; exact Readable.slice h.image 0x1958 32 (by decide : 0x1958 + 32 ≤ 0x1998),
    config := by rw [region.config]; exact Readable.slice h.image 0x1830 72 (by decide : 0x1830 + 72 ≤ 0x1998),
    result := by rw [region.output]; exact Writable.slice h.stackWrite 1560 32 (by decide : 1560 + 32 ≤ 1808),
    link := by rw [region.link]; exact Readable.slice h.stackRead 912 8 (by decide : 912 + 8 ≤ 1808),
    frameRead := by rw [region.frame]; exact readFrame.read,
    frameWrite := by rw [region.frame]; exact writeFrame.write,
    frameInput := by rw [region.frame, region.source]; exact regionSlices_disjoint _ _ _ _ _ h.stackRead.extent (by decide) (by decide : 1656 + 32 ≤ 1808),
    frameExponent := by
      rw [region.frame, region.exponent]
      exact disjoint_subsets h.stackCode frameOwn
        (regionSlice_inside _ _ _ h.image.extent (by decide : 0x1958 + 32 ≤ 0x1998))
    frameTable := by
      rw [region.frame, region.config]
      exact disjoint_subsets h.stackCode frameOwn
        (regionSlice_inside _ _ _ h.image.extent (by decide : 0x1830 + 72 ≤ 0x1998))
    frameResult := by rw [region.frame, region.output]; exact regionSlices_disjoint _ _ _ _ _ h.stackRead.extent (by decide) (by decide : 1560 + 32 ≤ 1808),
    frameLink := by rw [region.frame, region.link]; exact regionSlices_disjoint _ _ _ _ _ h.stackRead.extent (by decide) (by decide : 912 + 8 ≤ 1808),
    resultLink := by
      rw [region.output, region.link]
      intro p hit
      exact regionSlices_disjoint _ 912 8 1560 32 h.stackRead.extent (by decide) (by decide : 1560 + 32 ≤ 1808) p hit.symm,
    returnCanonical := by
      unfold returnSlot
      rw [returnPC]
      exact h.near _ (by decide : 0x2b6 < 0x1998),
    modulo := modulo, reduced := reduced, one := one
  }
  · have addr : powerBase s = s.rip + 0x1250#64 := by
      change s.rip + 0x470#64 + 0xde0#64 = _
      rw [BitVec.add_assoc]
      rfl
    unfold codeRegion
    rw [addr]
    change (regionSlice (linked s) 0x1250 (byteLength Crypto.P256.ModPow.X86_64.instructions)).Valid
    exact regionSlice_valid _ _ _ h.image.extent (by change _ ≤ 0x1998; decide +kernel)
  · have addr : powerBase s + BitVec.ofNat 64 multiplierOffset = s.rip + 0x1330#64 := by
      change (s.rip + 0x470#64 + 0xde0#64) + 0xe0#64 = _
      rw [BitVec.add_assoc, BitVec.add_assoc]
      rfl
    unfold childCodeRegion
    rw [addr]
    change (regionSlice (linked s) 0x1330 (byteLength Crypto.P256.ModMul.X86_64.instructions)).Valid
    exact regionSlice_valid _ _ _ h.image.extent (by change _ ≤ 0x1998; decide +kernel)

end Discv5.Imported.Secp256k1Verify.X86_64
