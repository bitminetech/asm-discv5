import ImportedProofs.Secp256k1Sign.RecordTextRightsARM64

namespace Discv5.RecordBuild.ARM64
open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address Region)
open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256 (regionSlice_inside stackRegion)
open Crypto.Secp256k1.Sign.ARM64 (borrowScope resultBuffer)
open Discv5.IDSign.ARM64 (Nested Loan Preserved Scheduled)
set_option maxRecDepth 42000
set_option maxHeartbeats 3300000

variable {state work base pc back : Address} {s t i : State} {m n : Memory} {word : Nat → BitVec 32}
    {scope : BorrowScope} {c : Nested false .linux base} {l : LinkLayout}

theorem sign_buffer_rights (pos : SignPosition state work c.cpu)
    (room : SignSpace state work 2032) (held : Held scope state work base)
    (grants : BufferAccess work c.cpu.mem) (kept : Preserved c scope t)
    (rights : OutputRights c.cpu t) : BufferAccess work t.mem := by
  have access (q : Address) (hit : (⟨work,2112⟩ : Region).Contains q) :
      t.mem.perm q = c.cpu.mem.perm q ∧ t.mem.canRead q 1 = true := by
    by_cases out : (resultBuffer c.cpu).Contains q
    · obtain ⟨j,hj,eq⟩ := contains_offset (p := c.cpu.readReg64 .x2) (size := 64) out
      subst q
      exact ⟨(rights j hj).1,(rights j hj).2 (grants.read _ hit)⟩
    have same : t.mem.cells q = c.cpu.mem.cells q := by
      apply kept q (.inr (held.upper q hit))
      rintro (scratch | output)
      · rw [pos.private_window] at scratch
        exact room.lower_workspace q ⟨regionSlice_inside _ 0 2032 room.valid
          (by change 0 + 2032 ≤ 2032;decide) q scratch, hit⟩
      · exact out output
    refine ⟨by unfold Memory.perm;rw [same],(canRead_cells_eq _ _ q 1 ?_).trans (grants.read q hit)⟩
    intro k hk
    rw [show k = 0 by omega,show BitVec.ofNat 64 0 = 0#64 by rfl,BitVec.add_zero]
    exact same
  refine ⟨fun q hit => (access q hit).2,?_⟩
  intro q hit
  simpa only [Memory.canWrite,Memory.allPerm,(access q hit).1] using grants.write q hit

theorem sign_publication_rights {addr : Address} (pos : SignPosition state work c.cpu)
    (room : SignSpace state work 2032) (held : Held scope state work base)
    (assets : PublicationAssets l addr state work c.cpu.mem) (kept : Preserved c scope t)
    (text : TextRights c.cpu.mem t.mem) : PublicationAssets l addr state work t.mem := by
  have cell q (hit : (⟨state,2096⟩ : Region).Contains q) :=
    kept q (held.live q (.inl hit)) (pos.protect room q (.inl hit))
  refine ⟨assets.helper.text text,assets.distinct,(canWrite_cells_eq _ _ _ 8 ?_).trans assets.length,
    fun q hit => (canWrite_cells_eq _ _ q 1 ?_).trans (assets.writable q hit)⟩
  · intro k hk
    apply cell
    have inside := offset_in (i := 184+k) room.stateValid (by omega)
    rw [BitVec.ofNat_add,← BitVec.add_assoc] at inside
    exact inside
  · intro k hk
    rw [show k = 0 by omega,show BitVec.ofNat 64 0 = 0#64 by rfl,BitVec.add_zero]
    exact cell q hit

theorem AfterAssets.retained {addr : Address} (assets : AfterAssets l addr state work i.mem)
    (pos : SignPosition state work c.cpu)
    (room : SignSpace state work 2032) (held : Held scope state work base)
    (loan : Loan c scope) (grant : SignGrant state work base i)
    (before : RecordBuild.Stable work 2032 96 i.mem c.cpu.mem)
    (kept : Preserved c scope t) (rights : OutputRights c.cpu t) :
    AfterAssets l addr state work t.mem := by
  have call := assets.updated before
  have text := sign_text_rights pos room loan grant before kept
  exact ⟨call.header.text text,call.octets.text text,call.body.text text,
    sign_publication_rights pos room held call.publication kept text,
    sign_buffer_rights pos room held call.buffer kept rights⟩

end Discv5.RecordBuild.ARM64
