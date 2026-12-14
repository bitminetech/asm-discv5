import ImportedProofs.Discv5ENRDecode.X86ZeroCall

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

open Discv5.Baseline (Region)
open Discv5.Zero.X86_64 (Grants Entry ImageLoaded memoryImage continuation)
open Discv5.Bucket.X86_64 (offset_in)

def clearGrants (a : Authority) : Grants where
  executable := a.executable
  readable := a.readable
  writable := a.writable

def clearImage := [Discv5.Zero.X86_64.image.toArray]
def clearCode (base : Val) : Region := ⟨clearBase base, 11⟩
def clearOutput (s : Cpu) : Region := ⟨s.regs.get .rdx, 3208⟩
def clearLink (s : Cpu) : Region := ⟨callSlot s, 8⟩

theorem clear_loaded {base : Val} {s : Cpu}
    (image : loaded clearImage base s) : ImageLoaded base s.mem := by
  unfold ImageLoaded memoryImage
  apply List.ext_getElem
  · simp
  · intro i _ fit
    rw [List.getElem_map, List.getElem_range]
    have same := image i fit
    change UInt8.ofBitVec (s.mem.read (base + BitVec.ofNat 64 i)) = Discv5.Zero.X86_64.image[i]! at same
    exact same.trans (getElem!_pos Discv5.Zero.X86_64.image i fit)

structure ClearRights (base : Val) (layout : LinkLayout) (a : Authority) (s : Cpu)
    : Prop extends EntryRights base layout a s where
  forward : s.flags.df = false
  alignment : (s.regs.get .rsp).toNat % 16 = 8
  zeroImage : loaded clearImage (clearBase base) s
  codeValid : (clearCode base).Valid
  outputValid : (clearOutput s).Valid
  linkValid : (clearLink s).Valid
  apartLink : (clearLink s).Disjoint (clearOutput s)
  codeGranted : ∀ p, (clearCode base).Contains p → a.executable p ∧ canonical p = true
  outputGranted : ∀ p, (clearOutput s).Contains p → a.writable p ∧ canonical p = true
  linkGranted : ∀ p, (clearLink s).Contains p → a.readable p ∧ a.writable p ∧ canonical p = true

variable {base : Val} {layout : LinkLayout} {a : Authority} {s : Cpu}

theorem ClearRights.setup (h : ClearRights base layout a s)
    (fits : 10240 ≤ (s.mem.readSize .q (s.regs.get .rsi)).toNat) :
    LinkedReplay (family base layout) a s (clearPrefixTrace layout s) (clearCall base layout s) := by
  apply h.toEntryRights.to_clear fits
  · rintro _ ⟨i, inside, rfl⟩
    have g := h.linkGranted _ (offset_in h.linkValid inside)
    exact ⟨g.2.2, g.2.1⟩
  · have g := h.codeGranted _ (offset_in h.codeValid (i := 0) (by decide : 0 < 11))
    simpa [clearCode] using g.2

theorem clear_address (base : Val) (layout : LinkLayout) (s : Cpu) :
    (clearCall base layout s).rip = clearBase base := by
  rw [clearBase, BitVec.sub_eq_add_neg]
  rfl

theorem ClearRights.entry (h : ClearRights base layout a s)
    (fits : 10240 ≤ (s.mem.readSize .q (s.regs.get .rsi)).toNat) :
    Entry (clearGrants a) (clearCall base layout s) := by
  let c := clearCall base layout s
  have pc : c.rip = clearBase base := clear_address _ _ _
  have dst : c.regs.rdi = s.regs.get .rdx := (entry_effect s h.live).output
  have sp : c.regs.rsp = callSlot s := h.toEntryRights.clear_stack
  have code : Discv5.Zero.X86_64.codeExtent c = clearCode base := by
    rw [Discv5.Zero.X86_64.codeExtent, pc]; rfl
  have link : Discv5.Zero.X86_64.returnSlot c = clearLink s := by
    rw [Discv5.Zero.X86_64.returnSlot, sp]; rfl
  have output : Discv5.Zero.X86_64.outputExtent c = clearOutput s := by
    rw [Discv5.Zero.X86_64.outputExtent, dst]; rfl
  have grants : Crypto.X86_64.Linked.CodeAuthority clearImage (clearBase base) a := by
    refine ⟨?_, h.code.separate⟩
    intro i fit
    exact (h.codeGranted _ (offset_in h.codeValid fit)).symm
  have img := clear_loaded ((h.setup fits).keeps_code grants h.zeroImage)
  have linkPC : continuation c = base + 55#64 := clear_link _ _ _
  have back := h.code.code 55 (by rw [size_eq]; decide)
  change Entry _ c
  constructor
  · rw [pc]; exact img
  · exact h.toEntryRights.frame.live
  · exact (entry_forward s h.live).trans h.forward
  · rw [code]; exact h.codeValid
  · rw [output]; exact h.outputValid
  · rw [link]; exact h.linkValid
  · rw [code, output]
    exact fun p r w => h.code.separate p (h.codeGranted p r).1 (h.outputGranted p w).1
  · rw [link, output]; exact h.apartLink
  · rw [sp, callSlot]
    have align := h.alignment
    rw [BitVec.toNat_sub, Nat.mod_mod_of_dvd _ (by decide), Nat.add_mod, align]
    decide
  · rw [linkPC]; exact back.1
  · rw [linkPC]; exact back.2
  · rw [linkPC, code]
    simp only [Region.Contains, clearCode, clearBase, BitVec.toNat_add, BitVec.toNat_sub, show (55#64).toNat = 55 from rfl,
      show (944#64).toNat = 944 from rfl]
    omega
  · rw [code]; exact h.codeGranted
  · rw [output]; exact h.outputGranted
  · rw [link]
    exact fun p r => ⟨(h.linkGranted p r).1, (h.linkGranted p r).2.2⟩

end Discv5.ENRDecode.X86_64
