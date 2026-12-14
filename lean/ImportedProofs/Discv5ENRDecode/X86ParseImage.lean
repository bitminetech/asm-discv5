import ImportedProofs.Discv5ENRDecode.X86ParseMemory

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

open Rlp.X86_64 (sites Site ImageLoaded readBytes)
open Rlp.Baseline (Placement)
open Discv5.RLPDecode (Invocation)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16000 in
theorem sites_fit : ∀ site ∈ sites, site.offset + site.length ≤ 1394 := by
  have checked : sites.all (fun site => decide (site.offset + site.length ≤ 1394)) = true := by
    decide +kernel
  exact fun site member => of_decide_eq_true (List.all_eq_true.mp checked site member)

theorem rlp_image_kept {m n : Mem} {start : Val} (image : ImageLoaded start m)
    (same : ∀ j < 1394, n.read (start + BitVec.ofNat 64 j) = m.read (start + BitVec.ofNat 64 j)) :
    ImageLoaded start n := by
  intro site member
  rw [← image site member]
  unfold readBytes
  apply congrArg Array.ofFn
  funext i
  have fit := sites_fit site member
  have idx := i.isLt
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, same _ (by omega)]

def parsePlace (base : Val) (layout : LinkLayout) (s : Cpu) : Placement where
  code := ⟨parseBase base layout, 1394⟩
  stack := ⟨s.regs.get .rsp - 160#64, 56⟩
  returnAddress := base + 109#64
  callerLink := ⟨callSlot s, 8⟩

def parseInvocation (s : Cpu) (extent off : Nat) (wire : ByteArray)
    (len : 0 < wire.size ∧ wire.size ≤ 300) : Invocation where
  site := .enr
  encoded := ⟨s.regs.get .rdi, extent⟩
  items := tableRegion s
  offset := off
  bytes := wire
  admitted := len
  capacity := rfl
  messageDescriptor := by intro eq; contradiction

def parseRequest (s : Cpu) (extent off : Nat) (wire : ByteArray) : Rlp.Layout.Call :=
  .decode ⟨s.regs.get .rdi, extent⟩ (tableRegion s) off wire

/-- Static entry grants. Every memory predicate here refers to the parent
    entry state. The callee's actual header, argument and stack conditions
    are established after replaying the intervening instructions. -/
structure ParseMapping (base : Val) (layout : LinkLayout) (a : Authority) (s : Cpu)
    (extent off : Nat) (wire : ByteArray) : Prop extends ParseRights base layout a s wire where
  input : Rlp.Layout.ByteListAt s.mem.read ⟨s.regs.get .rdi, extent⟩ off wire
  inputApart : ∀ i < extent, PreservedAddress s (s.regs.get .rdi + BitVec.ofNat 64 i)
  loaded : ImageLoaded (parseBase base layout) s.mem
  codeApart : ∀ i < 1394, PreservedAddress s (parseBase base layout + BitVec.ofNat 64 i)
  tableValid : (tableRegion s).Valid
  tableAlign : (itemsPtr s).toNat % 8 = 0
  tableApart : ∀ i < 8, ¬(clearLink s).Contains (itemsPtr s + BitVec.ofNat 64 i)
  stackRoom : 160 ≤ (s.regs.get .rsp).toNat
  placement : (parsePlace base layout s).valid (parseRequest s extent off wire) a
  canonicalAccess : ∀ p, (parsePlace base layout s).footprint (parseRequest s extent off wire) p →
    canonical p = true

variable {base : Val} {layout : LinkLayout} {a : Authority} {s t : Cpu} {extent off : Nat}
  {wire : ByteArray} {events : List Discv5.Zero.X86_64.Observation}

theorem ParseMapping.valid (h : ParseMapping base layout a s extent off wire)
    (run : Cleared base layout a s t events) :
    (parseRequest s extent off wire).valid (parseCall base layout t).mem.read := by
  refine ⟨bytes_kept h.input ?_, run.parse_sized h.toClearRights h.tableValid h.tableAlign h.tableApart⟩
  exact fun i fit => run.parse_keeps h.toClearRights _ (h.inputApart i fit)

theorem ParseMapping.image_loaded (h : ParseMapping base layout a s extent off wire)
    (run : Cleared base layout a s t events) :
    ImageLoaded (parseBase base layout) (parseCall base layout t).mem :=
  rlp_image_kept h.loaded fun i fit => run.parse_keeps h.toClearRights _ (h.codeApart i fit)

end Discv5.ENRDecode.X86_64
