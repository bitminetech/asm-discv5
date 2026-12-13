import ImportedProofs.Secp256k1Decompress.X86_64.Entry
import ImportedProofs.Secp256k1LiftX.X86_64.EntryAccess
import ImportedProofs.Secp256k1LiftX.X86_64.WrapperView

namespace Discv5.Imported.Secp256k1Decompress.X86_64

open X86
open Crypto.Baseline (Authority Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice stackRegion_slice regionSlice_inside regionSlice_valid
  regionSlices_disjoint disjoint_subsets frame_base_end)
open Crypto.HMACSHA256.X86_64 (saveSlots savedBase ScopedAuthority)
open Crypto.Poly1305.X86_64 (DataGrants data_grants_append callerEnter)
open Crypto.Kzg.FrMul.X86_64 (DataPermitted pushInstruction push_grants)
open Crypto.P256.ModPow.X86_64 (Readable Writable checked_access)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.P256.ModPow (encodeMont)
open Crypto.X86_64 (read64_write64)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (CodeAuthority LinkedReplay)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Secp256k1LiftX (prime sqrtExponent)
open Discv5.Imported.Secp256k1PointAffine.X86_64 (Readable.slice Writable.slice)

def stack (s : Cpu) : Region := stackRegion (s.regs.get .rsp) 656
def link (s : Cpu) : Region := ⟨s.regs.get .rsp, 8⟩
def linked (s : Cpu) : Region := ⟨s.rip, 0x2498⟩
def input (s : Cpu) : Region := ⟨s.regs.get .rdi, 33⟩
def output (s : Cpu) : Region := ⟨s.regs.get .rsi, 64⟩
def scope (s : Cpu) : BorrowScope where
  shared p := (input s).Contains p ∨ (linked s).Contains p ∨ (link s).Contains p
  exclusive p := (stack s).Contains p ∨ (output s).Contains p

def globalField (s : Cpu) : Val := s.rip + 0x2308#64

structure Entry (s : Cpu) (a : Authority) : Prop where
  live : s.ms = none
  code : ∀ r, loaded ((family s.rip).bytes r) ((family s.rip).address r) s
  executable : ∀ r, CodeAuthority ((family s.rip).bytes r) ((family s.rip).address r) a
  image : Readable (linked s) a
  inputRead : Readable (input s) a
  outputWrite : Writable (output s) a
  stackRead : Readable (stack s) a
  stackWrite : Writable (stack s) a
  linkRead : Readable (link s) a
  room : 656 ≤ (s.regs.get .rsp).toNat
  alignment : (s.regs.get .rsp).toNat % 16 = 8
  stackInput : (stack s).Disjoint (input s)
  stackOutput : (stack s).Disjoint (output s)
  stackCode : (stack s).Disjoint (linked s)
  outputInput : (output s).Disjoint (input s)
  outputCode : (output s).Disjoint (linked s)
  outputLink : (output s).Disjoint (link s)
  canonicalLink : canonical (Secp256k1LiftX.X86_64.returnPC s) = true
  outsideLink : ¬ (linked s).Contains (Secp256k1LiftX.X86_64.returnPC s)
  modulus : (readLimbs s.mem (globalField s)).value = prime
  inverse : (s.mem.readSize .q (globalField s + 32#64)).toNat = 0xd838091dd2253531
  one : (readLimbs s.mem (globalField s + 40#64)).value = encodeMont prime 1
  r2 : (readLimbs s.mem (globalField s + 72#64)).value = 0x1000007a2000e90a1
  seven : (readLimbs s.mem (s.rip + 0x2438#64)).value = encodeMont prime 7
  squareExponent : (readLimbs s.mem (s.rip + 0x2478#64)).value = sqrtExponent
  inverseExponent : (readLimbs s.mem (s.rip + 0x2458#64)).value = Secp256k1PointAffine.inverseExponent

theorem Entry.near {s : Cpu} {a : Authority} (h : Entry s a)
    (off : Nat) (fits : off < 0x2498) : canonical (s.rip + BitVec.ofNat 64 off) = true := by
  exact (h.image.read _ (caller_region_contains_offset _ h.image.extent off fits)).1

private theorem push_data {a : Authority} (slots : List (GPR × Nat)) (s : Cpu)
    (grants : Crypto.Kzg.FrMul.X86_64.DataGrants a (slots.map pushInstruction) s) :
    DataGrants a (slots.map pushInstruction) s := by
  induction slots generalizing s with
  | nil => exact trivial
  | cons slot rest ih => exact ⟨grants.1, ih _ grants.2⟩

theorem Entry.prologue_data {s : Cpu} {a : Authority} (h : Entry s a) :
    DataGrants a entry s := by
  let saved := regionSlice (stack s) 608 48
  have grant := Writable.slice h.stackWrite 608 48 (by decide : 608 + 48 ≤ 656)
  have base : saved.base = savedBase s := by
    change (regionSlice (stack s) 608 48).base = _
    rw [stack, stackRegion_slice _ _ _ _ (by decide)]
    rfl
  have slots (off : Nat) (fit : off + 8 ≤ 48) : DataPermitted a ⟨true, savedBase s + BitVec.ofNat 64 off, 8⟩ := by
    rw [← base]
    exact checked_access (r := saved) true grant.extent grant.write off 8 fit
  have reserves : DataGrants a (saveSlots.map pushInstruction) s :=
    push_data _ _ (push_grants saveSlots (savedBase s) s h.live (BitVec.sub_add_cancel _ _).symm slots)
  unfold entry callerEnter
  rw [data_grants_append, data_grants_append]
  exact ⟨⟨reserves, ⟨⟨[], rfl, by simp⟩, trivial⟩⟩,
    ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩

theorem Entry.child_slot {s : Cpu} {a : Authority} (h : Entry s a) :
    DataPermitted a ⟨true, s.regs.get .rsp - 224#64, 8⟩ := by
  have addr : (stack s).base + BitVec.ofNat 64 432 = s.regs.get .rsp - 224#64 := by
    change s.regs.get .rsp - 656#64 + 432#64 = _
    bv_omega
  rw [← addr]
  exact checked_access true h.stackWrite.extent h.stackWrite.write 432 8 (by decide : 432 + 8 ≤ 656)

theorem Entry.lift_run {s : Cpu} {a : Authority} (h : Entry s a) :
    LinkedReplay (family s.rip) a s (liftCallEvents s) (liftState s) :=
  let code := h.executable .decompress
  lift_prefix h.live (h.code .decompress) ⟨code.code, code.separate⟩ h.prologue_data h.child_slot

theorem Entry.lift_args {s : Cpu} {a : Authority} (h : Entry s a) : LiftArguments s :=
  lift_arguments s h.live (h.near 0xfb0 (by decide))

theorem Entry.lift_link {s : Cpu} {a : Authority} (h : Entry s a) :
    Secp256k1LiftX.X86_64.returnPC (liftState s) = s.rip + 0x22#64 := by
  unfold Secp256k1LiftX.X86_64.returnPC
  rw [h.lift_args.stack, h.lift_args.memory, read64_write64]

end Discv5.Imported.Secp256k1Decompress.X86_64
