import ImportedProofs.Discv5ENRDecode.RISCV64.ScanMove

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.RISCV64.LinuxRAM (RAMFrame mappedBytes)
open Crypto.AES128CTR.RISCV64 (validAES)

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000



open Crypto.Reference (ByteList)
open Rlp.Reference (Record recordAt WellFormed)
open Portable (sequenceShape acceptedPrefix)

variable {linked : LinkedImage} {s u v : CPU} {size : Nat} {input : ByteList} {rows : Array Record}


variable {value key : Record} {site n : Nat} {t : CPU}

variable {layout : TranslatedMemory} {ram : Addr → Prop} {m start out mid : RegisterMachine}
  {src dst : Addr} {peers left right : List (Option (PeerWrite layout ram))}
  {p q : Plan}

variable {placement : CopyLayout} {slot i j : Nat} {mask : Addr} {a : Action}

theorem ScanHost.ipv4 (env : ScanHost layout ram linked start s input size placement)
    (here : Live layout ram start s m u) (f : Frozen s u) (reads : Readable u.mem (outputBuffer s))
    (r : Reading linked s input rows u) (atField : FieldAt linked s u input key value)
    (len : value.length = 4) (pc : u.pc = linkedAddress linked + 512#64)
    (time : peers.length = ticks (actionScript linked s input value .ipv4)) :
    ∃ final t, ScanPath layout ram linked start s m peers
        (actionScript linked s input value .ipv4) final t ∧
      Applied linked s input rows u t value .ipv4 := by
  obtain ⟨first, child, kept, args⟩ := r.enter512 atField env.buffers len pc
  obtain ⟨l,rp,rfl,hl,hr⟩ := split_script peers
    [.parent (plan512 linked +++ jalPlan linked 520), .move (payloadStart s input value) (fieldPtr s 80) 4]
    [.parent (plan524 linked s)] time
  have fit := atField.valFit
  rw [len] at fit
  obtain ⟨mid, v, path, moved⟩ := env.copy_value (slot := 80) here f reads fit (by decide)
    first child kept args hl
  rw [single_parent] at hr
  have next : v.pc = linkedAddress linked + 524#64 := by rw [moved.pc]; cases linked <;> rfl
  obtain ⟨finished, write⟩ := moved.reading.set524 env.buffers env.enough path.live.perms moved.reads next
  obtain ⟨final, last⟩ := finished.path.scan env.platform path.live hr
  rw [moved.mem] at write
  exact ⟨_, _, path.append last, finished.image, finished.read, moved.outside.trans finished.outside,
    moved.indices.trans finished.indices, finished.next, finished.mask.trans moved.fields, write⟩

theorem ScanHost.ipv6 (env : ScanHost layout ram linked start s input size placement)
    (here : Live layout ram start s m u) (f : Frozen s u) (reads : Readable u.mem (outputBuffer s))
    (r : Reading linked s input rows u) (atField : FieldAt linked s u input key value)
    (len : value.length = 16) (pc : u.pc = linkedAddress linked + 634#64)
    (time : peers.length = ticks (actionScript linked s input value .ipv6)) :
    ∃ final t, ScanPath layout ram linked start s m peers
        (actionScript linked s input value .ipv6) final t ∧
      Applied linked s input rows u t value .ipv6 := by
  obtain ⟨first, child, kept, args⟩ := r.enter634 atField env.buffers len pc
  obtain ⟨l,rp,rfl,hl,hr⟩ := split_script peers
    [.parent (plan634 linked +++ jalPlan linked 642), .move (payloadStart s input value) (fieldPtr s 96) 16]
    [.parent (plan646 linked s)] time
  have fit := atField.valFit
  rw [len] at fit
  obtain ⟨mid, v, path, moved⟩ := env.copy_value (slot := 96) here f reads fit (by decide)
    first child kept args hl
  rw [single_parent] at hr
  have next : v.pc = linkedAddress linked + 646#64 := by rw [moved.pc]; cases linked <;> rfl
  obtain ⟨finished, write⟩ := moved.reading.set646 env.buffers env.enough path.live.perms moved.reads next
  obtain ⟨final, last⟩ := finished.path.scan env.platform path.live hr
  rw [moved.mem] at write
  exact ⟨_, _, path.append last, finished.image, finished.read, moved.outside.trans finished.outside,
    moved.indices.trans finished.indices, finished.next, finished.mask.trans moved.fields, write⟩

theorem ScanHost.secp (env : ScanHost layout ram linked start s input size placement)
    (here : Live layout ram start s m u) (f : Frozen s u) (reads : Readable u.mem (outputBuffer s))
    (r : Reading linked s input rows u) (atField : FieldAt linked s u input key value)
    (len : value.length = 33) (pc : u.pc = linkedAddress linked + 796#64)
    (time : peers.length = ticks (actionScript linked s input value .secp)) :
    ∃ final t, ScanPath layout ram linked start s m peers
        (actionScript linked s input value .secp) final t ∧
      Applied linked s input rows u t value .secp := by
  obtain ⟨first, child, kept, args⟩ := r.enter796 atField env.buffers len pc
  obtain ⟨l,rp,rfl,hl,hr⟩ := split_script peers
    [.parent (plan796 linked +++ jalPlan linked 806), .move (payloadStart s input value) (fieldPtr s 32) 33]
    [.parent (plan810 linked)] time
  have fit := atField.valFit
  rw [len] at fit
  obtain ⟨mid, v, path, moved⟩ := env.copy_value (slot := 32) here f reads fit (by decide)
    first child kept args hl
  rw [single_parent] at hr
  have next : v.pc = linkedAddress linked + 810#64 := by rw [moved.pc]; cases linked <;> rfl
  obtain ⟨run, reading, indices, mem, flags, done⟩ := moved.reading.mark810 next
  obtain ⟨final, last⟩ := run.scan env.platform path.live hr
  rw [moved.fields] at flags
  exact ⟨_, _, path.append last, reading, by rw [mem]; exact moved.reads,
    fun a h => by rw [mem]; exact moved.outside a h,
    moved.indices.trans indices, done, flags, mem.trans moved.mem⟩

end Discv5.ENRDecode.RISCV64
