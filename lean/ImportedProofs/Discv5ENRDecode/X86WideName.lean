import ImportedProofs.Discv5ENRDecode.X86Octet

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

open Rlp.Reference (Record)

variable {base : Val} {layout : LinkLayout} {s t u : Cpu} {a : Authority} {off : Nat}
  {wire : ByteArray} {rows : Array Record}

set_option maxRecDepth 14000
set_option maxHeartbeats 3000000


variable {key value : Record}

def fourName (t : Cpu) := nameTest (loadDword t .rax .rsi 2) .d .rax 16 4 100 2

theorem ScanState.four_name (r : ScanState s t a off wire rows)
    (names : NameMapping base layout a s)
    (pc : t.rip = base + 778#64) (image : loaded (chunks layout) base t)
    (code : CodeAuthority (chunks layout) base a) (table : loaded nameImage (namePtr base) t)
    (args : Dispatch base s t off key value) (fit : key.offset + 4 ≤ wire.size) :
    LinkedReplay (family base layout) a t (parentTrace Block.at778.ops t) (fourName t) ∧
    ScanState s (fourName t) a off wire rows ∧ Dispatch base s (fourName t) off key value ∧
    (fourName t).rip = if matchesName .d (Value.trunc .d (wireBits wire key.offset 4)) 16
      then base + 786#64 else base + 886#64 := by
  have first := run_load_dword a t .rax .rsi 2 r.regs.live (by
    rw [args.keyArgs.ptr]; exact r.bytes.grant _ _ fit)
  have bytes : (loadDword t .rax .rsi 2).regs.get .rax = Value.trunc .d (wireBits wire key.offset 4) := by
    simp only [loadDword, Regs.get_set_same, args.keyArgs.ptr, keyAddress, Mem.readSize,
      show Size.d.bytes = 4 from rfl, r.bytes.read_bits _ _ fit]
    rfl
  have ptr : (loadDword t .rax .rsi 2).regs.get .r11 = namePtr base := args.names
  have here : (loadDword t .rax .rsi 2).rip = base + 780#64 := by
    change t.rip + 2#64 = _
    rw [pc, BitVec.add_assoc]; rfl
  have last := run_name_test a _ .d .rax 16 4 100 2 first.live
    (by rw [ptr]; exact names.read 16 4 (by decide))
    (by simp only [here, BitVec.add_assoc]; exact (code.code 886 (by rw [size_eq]; decide)).1)
  have run : Run a t Block.at778.ops (fourName t) := first.append last
  refine ⟨run.replay (b := .at778) pc image code, ⟨⟨⟨r.regs.live, r.regs.forward, r.regs.stack, r.regs.input, r.regs.scratch, r.regs.output⟩,
    ⟨r.frame.live, r.frame.stack, r.frame.link, r.frame.saved⟩, r.table, r.root, r.count⟩,
    r.payload, r.bytes, r.signature, r.seq⟩, ⟨⟨args.keyArgs.ptr, args.keyArgs.width⟩, args.payload, args.size, args.names⟩, ?_⟩
  have cmp := name_decision (t := loadDword t .rax .rsi 2) table ptr .d .rax 16 4 100 2 (by decide)
  simp only [bytes, here, BitVec.add_assoc] at cmp
  exact cmp

def eightName (t : Cpu) := nameTest (loadWord t .rax .rsi 0 3) .q .rax 24 4 44 2

theorem ScanState.eight_name (r : ScanState s t a off wire rows)
    (names : NameMapping base layout a s)
    (pc : t.rip = base + 833#64) (image : loaded (chunks layout) base t)
    (code : CodeAuthority (chunks layout) base a) (table : loaded nameImage (namePtr base) t)
    (args : Dispatch base s t off key value) (fit : key.offset + 8 ≤ wire.size) :
    LinkedReplay (family base layout) a t (parentTrace Block.at833.ops t) (eightName t) ∧
    ScanState s (eightName t) a off wire rows ∧ Dispatch base s (eightName t) off key value ∧
    (eightName t).rip = if matchesName .q (wireBits wire key.offset 8) 24
      then base + 842#64 else base + 886#64 := by
  have first := run_load a t .rax .rsi 0 3 r.regs.live (by
    rw [args.keyArgs.ptr]; simpa using r.bytes.grant _ _ fit)
  have bytes : (loadWord t .rax .rsi 0 3).regs.get .rax = wireBits wire key.offset 8 := by
    simp only [loadWord, Regs.get_set_same, args.keyArgs.ptr, keyAddress, Mem.readSize,
      show Size.q.bytes = 8 from rfl, show (0 : Val) = 0#64 from rfl, BitVec.add_zero, r.bytes.read_bits _ _ fit]
  have ptr : (loadWord t .rax .rsi 0 3).regs.get .r11 = namePtr base := args.names
  have here : (loadWord t .rax .rsi 0 3).rip = base + 836#64 := by
    change t.rip + 3#64 = _
    rw [pc, BitVec.add_assoc]; rfl
  have last := run_name_test a _ .q .rax 24 4 44 2 first.live
    (by rw [ptr]; exact names.read 24 8 (by decide))
    (by simp only [here, BitVec.add_assoc]; exact (code.code 886 (by rw [size_eq]; decide)).1)
  have run : Run a t Block.at833.ops (eightName t) := first.append last
  refine ⟨run.replay (b := .at833) pc image code, ⟨⟨⟨r.regs.live, r.regs.forward, r.regs.stack, r.regs.input, r.regs.scratch, r.regs.output⟩,
    ⟨r.frame.live, r.frame.stack, r.frame.link, r.frame.saved⟩, r.table, r.root, r.count⟩,
    r.payload, r.bytes, r.signature, r.seq⟩, ⟨⟨args.keyArgs.ptr, args.keyArgs.width⟩, args.payload, args.size, args.names⟩, ?_⟩
  have cmp := name_decision (t := loadWord t .rax .rsi 0 3) table ptr .q .rax 24 4 44 2 (by decide)
  simp only [bytes, here, BitVec.add_assoc] at cmp
  exact cmp

def ninthName (t : Cpu) := nameTest (loadOctet t .rax 8) .b .rax 32 4 34 2

theorem ScanState.ninth_name (r : ScanState s t a off wire rows)
    (names : NameMapping base layout a s)
    (pc : t.rip = base + 842#64) (image : loaded (chunks layout) base t)
    (code : CodeAuthority (chunks layout) base a) (table : loaded nameImage (namePtr base) t)
    (args : Dispatch base s t off key value) (fit : key.offset + 9 ≤ wire.size) :
    LinkedReplay (family base layout) a t (parentTrace Block.at842.ops t) (ninthName t) ∧
    ScanState s (ninthName t) a off wire rows ∧ Dispatch base s (ninthName t) off key value ∧
    (ninthName t).rip = if matchesName .b (octetValue wire.data[key.offset+8]!) 32
      then base + 852#64 else base + 886#64 := by
  obtain ⟨first, bytes⟩ := r.octet .rax 8 args.keyArgs.ptr (by omega)
  have ptr : (loadOctet t .rax 8).regs.get .r11 = namePtr base := args.names
  have here : (loadOctet t .rax 8).rip = base + 846#64 := by
    change t.rip + 4#64 = _
    rw [pc, BitVec.add_assoc]; rfl
  have last := run_name_test a _ .b .rax 32 4 34 2 first.live
    (by rw [ptr]; exact names.read 32 1 (by decide))
    (by simp only [here, BitVec.add_assoc]; exact (code.code 886 (by rw [size_eq]; decide)).1)
  have run : Run a t Block.at842.ops (ninthName t) := first.append last
  refine ⟨run.replay (b := .at842) pc image code, ⟨⟨⟨r.regs.live, r.regs.forward, r.regs.stack, r.regs.input, r.regs.scratch, r.regs.output⟩,
    ⟨r.frame.live, r.frame.stack, r.frame.link, r.frame.saved⟩, r.table, r.root, r.count⟩,
    r.payload, r.bytes, r.signature, r.seq⟩, ⟨⟨args.keyArgs.ptr, args.keyArgs.width⟩, args.payload, args.size, args.names⟩, ?_⟩
  have cmp := name_decision (t := loadOctet t .rax 8) table ptr .b .rax 32 4 34 2 (by decide)
  simp only [bytes, here, BitVec.add_assoc] at cmp
  exact cmp

end Discv5.ENRDecode.X86_64
