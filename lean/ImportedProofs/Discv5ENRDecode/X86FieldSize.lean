import ImportedProofs.Discv5ENRDecode.X86OptionalFlag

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

def ipv4Size (t : Cpu) := checkSize t .r9 4 .ne 254 6

theorem ScanState.ipv4_size (r : ScanState s t a off wire rows)
    (pc : t.rip = base + 622#64) (image : loaded (chunks layout) base t)
    (code : CodeAuthority (chunks layout) base a) (args : Dispatch base s t off key value)
    (bound : value.length ≤ 300) :
    LinkedReplay (family base layout) a t (parentTrace Block.at622.ops t) (ipv4Size t) ∧
    ScanState s (ipv4Size t) a off wire rows ∧ Dispatch base s (ipv4Size t) off key value ∧
    (ipv4Size t).rip = if value.length = 4 then base + 632#64 else base + 886#64 := by
  have run : Run a t Block.at622.ops (ipv4Size t) :=
    run_size a t .r9 4 .ne 254 6 r.regs.live (by
      simp only [pc, BitVec.add_assoc]; exact (code.code 886 (by rw [size_eq]; decide)).1)
  refine ⟨run.replay (b := .at622) pc image code, ⟨⟨⟨r.regs.live, r.regs.forward, r.regs.stack, r.regs.input, r.regs.scratch, r.regs.output⟩,
    ⟨r.frame.live, r.frame.stack, r.frame.link, r.frame.saved⟩, r.table, r.root, r.count⟩,
    r.payload, r.bytes, r.signature, r.seq⟩,
    ⟨⟨args.keyArgs.ptr, args.keyArgs.width⟩, args.payload, args.size, args.names⟩, ?_⟩
  have cmp := size_branch .r9 4 254 6 _ bound args.size (by decide)
  simp only [pc, BitVec.add_assoc] at cmp
  exact cmp

def ipv6Size (t : Cpu) := checkSize t .r9 16 .ne 139 6

theorem ScanState.ipv6_size (r : ScanState s t a off wire rows)
    (pc : t.rip = base + 737#64) (image : loaded (chunks layout) base t)
    (code : CodeAuthority (chunks layout) base a) (args : Dispatch base s t off key value)
    (bound : value.length ≤ 300) :
    LinkedReplay (family base layout) a t (parentTrace Block.at737.ops t) (ipv6Size t) ∧
    ScanState s (ipv6Size t) a off wire rows ∧ Dispatch base s (ipv6Size t) off key value ∧
    (ipv6Size t).rip = if value.length = 16 then base + 747#64 else base + 886#64 := by
  have run : Run a t Block.at737.ops (ipv6Size t) :=
    run_size a t .r9 16 .ne 139 6 r.regs.live (by
      simp only [pc, BitVec.add_assoc]; exact (code.code 886 (by rw [size_eq]; decide)).1)
  refine ⟨run.replay (b := .at737) pc image code, ⟨⟨⟨r.regs.live, r.regs.forward, r.regs.stack, r.regs.input, r.regs.scratch, r.regs.output⟩,
    ⟨r.frame.live, r.frame.stack, r.frame.link, r.frame.saved⟩, r.table, r.root, r.count⟩,
    r.payload, r.bytes, r.signature, r.seq⟩,
    ⟨⟨args.keyArgs.ptr, args.keyArgs.width⟩, args.payload, args.size, args.names⟩, ?_⟩
  have cmp := size_branch .r9 16 139 6 _ bound args.size (by decide)
  simp only [pc, BitVec.add_assoc] at cmp
  exact cmp

def secpSize (t : Cpu) := checkSize t .r9 33 .ne 296 6

theorem ScanState.secp_size (r : ScanState s t a off wire rows)
    (pc : t.rip = base + 852#64) (image : loaded (chunks layout) base t)
    (code : CodeAuthority (chunks layout) base a) (args : Dispatch base s t off key value)
    (bound : value.length ≤ 300) :
    LinkedReplay (family base layout) a t (parentTrace Block.at852.ops t) (secpSize t) ∧
    ScanState s (secpSize t) a off wire rows ∧ Dispatch base s (secpSize t) off key value ∧
    (secpSize t).rip = if value.length = 33 then base + 862#64 else base + 1158#64 := by
  have run : Run a t Block.at852.ops (secpSize t) :=
    run_size a t .r9 33 .ne 296 6 r.regs.live (by
      simp only [pc, BitVec.add_assoc]; exact (code.code 1158 (by rw [size_eq]; decide)).1)
  refine ⟨run.replay (b := .at852) pc image code, ⟨⟨⟨r.regs.live, r.regs.forward, r.regs.stack, r.regs.input, r.regs.scratch, r.regs.output⟩,
    ⟨r.frame.live, r.frame.stack, r.frame.link, r.frame.saved⟩, r.table, r.root, r.count⟩,
    r.payload, r.bytes, r.signature, r.seq⟩,
    ⟨⟨args.keyArgs.ptr, args.keyArgs.width⟩, args.payload, args.size, args.names⟩, ?_⟩
  have cmp := size_branch .r9 33 296 6 _ bound args.size (by decide)
  simp only [pc, BitVec.add_assoc] at cmp
  exact cmp

def storeIPv4 (t : Cpu) (src : GPR) (disp : Val) (n : Nat) :=
  {t with
    mem := putField t.mem (t.regs.get .r12) disp (t.regs.get src),
    rip := t.rip + BitVec.ofNat 64 n}

theorem run_store_ipv4 (a : Authority) (t : Cpu) (src : GPR) (disp : Val) (n : Nat)
    (live : t.ms = none) (write : DataPermitted a ⟨true, t.regs.get .r12 + disp, 4⟩) :
    Run a t [⟨.mov .d (.mem (baseAddress .r12 disp)) (.reg src), n⟩] (storeIPv4 t src disp n) := by
  refine ⟨⟨⟨[⟨true, t.regs.get .r12 + disp, 4⟩], ?_, by simpa using write⟩, trivial⟩, ?_, live⟩
  · change some [(⟨true, (baseAddress .r12 disp).addr t (t.rip + BitVec.ofNat 64 n), 4⟩ :
      Crypto.ARM64.Imported.DataAccess)] = _
    rw [address_at]
  · simp only [execute, List.foldl_cons, List.foldl_nil]
    rw [step_mov_mem_reg _ _ _ live rfl, address_at]
    rfl


end Discv5.ENRDecode.X86_64
