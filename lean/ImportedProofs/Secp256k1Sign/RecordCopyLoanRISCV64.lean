import ImportedProofs.Secp256k1Sign.RecordBodyArgsRISCV64

namespace Discv5.RecordBuild.RISCV64
open Discv5.Baseline (Address Region)
open Discv5.Copy.RISCV64
open LeanRV64D Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory)

structure CopyLoan (layout : TranslatedMemory) (p : Placement) (base : Address)
    (src dst : Region) (s : RegisterMachine) : Prop where
  loaded : CodeLoaded p base s
  pc : s.regs.get? .PC = some base
  ptr : s.regs.get? .x10 = some (pointer s)
  data : s.regs.get? .x11 = some (sourcePointer s)
  size : s.regs.get? .x12 = some (count s)
  ra : s.regs.get? .x1 = some (link s)
  text : (codeRegion base).Valid
  separate : (codeRegion base).Disjoint dst
  aligned : base.toNat % 4 = 0
  stack : ∃ sp, s.regs.get? .x2 = some sp ∧ sp.toNat % 16 = 0
  linkAligned : Sail.BitVec.access (link s) 0 = 0#1
  executable : p.executable (link s)
  outside : ¬ (codeRegion base).Contains (link s)
  platform : LinuxBoundary p s (codeRegion base) src dst
  map : ∀ q, p.physical q = layout.backing q
  codeSeen : ∀ q, (codeRegion base).Contains q → layout.observed q
  readSeen : ∀ q, src.Contains q → layout.observed q
  writeSeen : ∀ q, dst.Contains q → layout.observed q
  exclusive : ∀ a, dst.Contains a → ∀ q, layout.observed q → layout.backing q = layout.backing a → q = a

variable {layout : TranslatedMemory} {p : Placement} {base : Address} {s : RegisterMachine}
  {src dst : Region}

theorem CopyLoan.entry (loan : CopyLoan layout p base src dst s)
    (read : Slice src (input s)) (write : Slice dst (output s))
    (away : (input s).Disjoint (output s)) : Entry p base s := by
  refine ⟨loan.loaded,loan.pc,loan.ptr,loan.data,loan.size,loan.ra,loan.text,read.valid,away,write.valid,
    fun a ha hb => loan.separate a ha (write.contained _ hb),loan.aligned,loan.stack,loan.linkAligned,
    loan.executable,loan.outside,?_⟩
  let os := loan.platform
  exact ⟨os.user,os.profile,os.fetchRAM,
    fun t keep frame a ha => os.inputRAM t keep frame a (read.contained _ ha),
    fun t keep frame a ha => os.addressUnmasked t keep frame a (read.contained _ ha),
    os.dataProfile,fun a ha => os.readGrant a (read.contained _ ha),
    fun t keep frame a ha => os.storeRAM t keep frame a (write.contained _ ha),
    os.execGrant,fun a ha => os.writeGrant a (write.contained _ ha),
    os.codeOrdinary,fun a ha => os.inputOrdinary a (read.contained _ ha),
    fun a ha => os.outputOrdinary a (write.contained _ ha),
    fun a b ha hb => os.disjoint a b ha (write.contained _ hb),
    fun a b ha hb => os.buffersDisjoint a b (read.contained _ ha) (write.contained _ hb),
    fun a b ha hb => os.distinct a b (write.contained _ ha) (write.contained _ hb)⟩

theorem CopyLoan.run {m : Arm64.Memory} {bs : Bytes} (loan : CopyLoan layout p base src dst s)
    (read : Slice src (input s)) (write : Slice dst (output s))
    (away : (input s).Disjoint (output s)) (view : layout.Agrees s m)
    (len : (output s).size = bs.length) (buf : Buffer m (sourcePointer s) bs)
    (plan : Policy layout p) (tick : Nat) :
    ∃ t events, Transfer layout p base s t m bs events plan tick := by
  have seen := fun a h => loan.readSeen a (read.contained a h)
  have dest (i : Nat) (hi : i < (output s).size) :=
    write.contained _ (offset_in write.valid hi)
  apply transfer (loan.entry read write away) len buf loan.map view _ _ _ plan tick
  · exact fun i hi => seen _ (offset_in read.valid (show i < (input s).size from len.symm ▸ hi))
  · exact fun i hi => loan.exclusive _ (dest i (len.symm ▸ hi))
  · exact IDSign.RISCV64.copy_peer_authority loan.map (fun _ h => h) loan.codeSeen seen
      (fun i h => loan.writeSeen _ (dest i h))

end Discv5.RecordBuild.RISCV64
