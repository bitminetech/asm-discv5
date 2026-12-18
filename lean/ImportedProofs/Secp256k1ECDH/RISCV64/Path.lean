import ImportedProofs.Secp256k1ECDH.RISCV64.FirstReturn

namespace Discv5.Imported.Secp256k1ECDH.RISCV64

open Crypto.RISCV64 (CPU Access Addr memoryEvent)
open Crypto.RISCV64.Linked (Replay Images)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions permitted_access_borrow)
open Crypto.Keccak256 (byteLength)

set_option maxRecDepth 26000
set_option maxHeartbeats 4000000

inductive Slice : Nat → List (Array UInt8) → Prop where
  | check : Slice 0x2c scalarBytes
  | setup : Slice 0x1ba setupBytes
  | affine : Slice 0x1cc affineBytes
  | before : Slice 0x1d4 beforeBytes
  | after : Slice 0x1de afterBytes
  | leave : Slice 0x2ec leaveBytes

theorem Slice.fits {off bytes} (slice : Slice off bytes) :
    off + (byteLength bytes + 2) ≤ 0x28e8 := by
  cases slice <;> decide +kernel

theorem Slice.loaded {off bytes} (slice : Slice off bytes) {s : CPU} {base : Addr}
    (text : Text base instructions s) :
    Crypto.RISCV64.Linked.Loaded (part (base + BitVec.ofNat 64 off) bytes) s.mem := by
  cases slice with
  | check => exact (text.slice 20 114 0x2c (by decide +kernel) (by decide)).loaded
  | setup => exact (text.slice 134 8 0x1ba (by decide +kernel) (by decide)).loaded
  | affine => exact (text.slice 142 3 0x1cc (by decide +kernel) (by decide)).loaded
  | before => exact (text.slice 145 2 0x1d4 (by decide +kernel) (by decide)).loaded
  | after => exact (text.slice 148 70 0x1de (by decide +kernel) (by decide)).loaded
  | leave => exact (text.slice 218 15 0x2ec (by decide +kernel) (by decide)).loaded

/-- All the core segments use the linked decoder. The single ORI uses the
wrapper decoder with its own instruction fetch certificate. -/
inductive Path (base : Addr) : CPU → List (List Access) → CPU → Prop where
  | main {u events v} (trace : Replay (images base) u events v) : Path base u events v
  | chunk {u events v} {off : Nat} {bytes : List (Array UInt8)}
      (trace : Replay (part (base + BitVec.ofNat 64 off) bytes) u events v)
      (site : Slice off bytes) : Path base u events v
  | tag {u} (grant : TagFetch base u) : Path base u [orTag.accesses u] (orTag.step u)
  | append {u v w left right} (first : Path base u left v) (second : Path base v right w) :
      Path base u (left ++ right) w

theorem Path.before {s u v : CPU} {events} {link : Addr}
    (path : Path s.pc u events v) (h : Entry s) (away : ¬ (linked s).Contains link) :
    Before link events := by
  generalize eq : s.pc = base at path
  induction path with
  | main trace => subst base; exact h.before_return trace away
  | chunk trace fit => subst base; exact h.part_before trace fit.fits away
  | @tag t grant =>
    intro group hit n early
    rw [List.mem_singleton.mp hit] at early
    change some (Access.fetch t.pc 4) = some (.fetch link n) at early
    have addr := (Access.fetch.inj (Option.some.inj early)).1
    apply away
    rw [← addr, grant.pc, ← eq]
    exact caller_region_contains_offset (linked s) h.imageRead.extent 0x1da (by change 0x1da < 0x28e8; decide)
  | append _ _ ih jh => exact ih.append jh

theorem Path.perm {base : Addr} {s t : CPU} {events}
    (path : Path base s events t) : ∀ p, t.mem.perm p = s.mem.perm p := by
  induction path with
  | main trace | chunk trace _ => exact trace.keeps_permissions
  | tag grant => exact fun _ => rfl
  | append _ _ ih jh => exact fun p => (jh p).trans (ih p)

theorem Path.borrowed {base : Addr} {s t : CPU} {events} {scope : BorrowScope}
    (path : Path base s events t) (grants : ScopedPermissions scope s.mem) :
    ∀ group ∈ events, ∀ a ∈ group, CallAccess scope (memoryEvent a) := by
  induction path with
  | main trace | chunk trace _ => exact trace.borrowed_accesses grants
  | tag grant =>
    intro group hit a member
    rw [List.mem_singleton.mp hit] at member
    exact permitted_access_borrow grants _ (List.all_eq_true.mp grant.allowed _ member)
  | append left _ ih jh =>
    intro group hit
    exact (List.mem_append.mp hit).elim (ih grants group) (jh (grants.preserved left.perm) group)

theorem ValidationTrace.path {s t : CPU} {events} (trace : ValidationTrace s t events) :
    Path s.pc s events t := by
  cases trace with
  | invalidPeer _ _ _ run => exact .main run
  | scalar _ _ _ run check _ _ =>
    exact Path.append (.main run) (.chunk (off := 0x2c) (bytes := scalarBytes) check .check)

theorem AcceptedTrace.path {s u t : CPU} {events} (trace : AcceptedTrace s u t events) :
    Path s.pc s events t := by
  obtain ⟨_, _, _, _, v, _, _, _, _, start, mul, norm, aff, rfl, _⟩ := trace
  have setup := Path.chunk (off := 0x1ba) (base := s.pc) start .setup
  have affine := Path.chunk (off := 0x1cc) (base := s.pc) norm .affine
  exact (((v.path.append setup).append (.main mul)).append affine).append (.main aff)

theorem Execution.path {s t : CPU} {events i} (trace : Execution s t events i) :
    Path s.pc s events t := by
  unfold Execution at trace
  split at trace
  · obtain ⟨_, _, _, accepted, _, rfl, writes, tail⟩ := trace
    have start := Path.chunk (off := 0x1d4) (base := s.pc) writes.before .before
    have finish := Path.chunk (off := 0x1de) (base := s.pc) writes.after .after
    have publish := (start.append (.tag writes.tag)).append finish
    exact (accepted.path.append publish).append (.chunk (off := 0x2ec) tail .leave)
  · obtain ⟨_, _, checked, _, rfl, tail⟩ := trace
    exact checked.path.append (.chunk (off := 0x2ec) tail .leave)

end Discv5.Imported.Secp256k1ECDH.RISCV64
